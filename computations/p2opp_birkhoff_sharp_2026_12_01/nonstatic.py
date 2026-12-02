"""Non-static (unsteered) twist sequences: SVD of B = Kh C Kh per charge block (Kern generic path), left/right CS functions
hU(x) = sum_{k>=1} (s_k/s0)|u_k|^2/|u_0|^2 (u = Phi^T U), hV likewise with W;  Delta <= 4 artanh(sqrt(sup hU sup hV)).
NUMERIC (multistart; slice-biased + random starts)."""
import numpy as np, sys, json
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
from scipy.optimize import minimize
spec = json.loads(open(sys.argv[1]).read()); tag = sys.argv[2]; outs = []
for name, tr in spec.items():
    ths = [(float(a), float(b)) for (a, b), r in tr]; assert all(r is None for _, r in tr), 'steered: not supported (breaks charge blocks)'
    K = Kern(ths, cut=1e-9)
    def hside(Q, side):
        ph = K.phis(Q); acc = 0; u0 = None
        for k, I, U, s, W in K.modes:
            X = U if side == 'U' else W.conj()
            a = K.Phi_b(ph, I) @ X if side == 'U' else K.Phi_b(ph, I).conj() @ W.conj()
            if s[0] == K.s0: u0 = a[:, 0]; a = a[:, 1:]; ss = s[1:]
            else: ss = s
            acc = acc + (np.abs(a) ** 2) @ (ss / K.s0)
        return acc / np.abs(u0) ** 2 + K.cut * 38416. / np.abs(u0) ** 2
    o = dict(name=name, ths=ths)
    for side in 'UV':
        f = lambda Q: np.concatenate([hside(Q[i:i + 1000], side) for i in range(0, len(Q), 1000)])
        S = slice_pts(20).reshape(-1, 16); hS = f(S); R = np.random.default_rng(2).normal(size=(1500, 16)); hR = f(R); best = (-1, None)
        for x0 in [S[i] for i in np.argsort(-hS)[:4]] + [R[i] for i in np.argsort(-hR)[:4]]:
            r = minimize(lambda q: -f(q[None])[0], x0, method='L-BFGS-B')
            if -r.fun > best[0]: best = (-r.fun, r.x)
        q = best[1].reshape(4, 4); q = q / np.linalg.norm(q, axis=1)[:, None]
        o['H' + side] = float(best[0]); o['slice_grid_' + side] = float(hS.max()); o['random_' + side] = float(hR.max()); o['dist_slice_' + side] = float(np.abs(q[:, :2]).max())
    e = np.sqrt(o['HU'] * o['HV']); o['Delta_CS_est'] = float(4 * np.arctanh(e)) if e < 1 else None
    QQ = np.concatenate([slice_pts(8).reshape(-1, 4, 4), np.random.default_rng(3).normal(size=(300, 4, 4))])
    Bt = K.kernel(QQ, QQ)[0]; o['imag_Bt'] = float(np.abs(Bt.imag).max()); o['sampled4pt'] = float(logcr_max(np.log(Bt.real))[0])
    print(json.dumps(o), flush=True); outs.append(o); json.dump(outs, open(f'results/nonstatic_{tag}.json', 'w'), indent=1)
res('end')
