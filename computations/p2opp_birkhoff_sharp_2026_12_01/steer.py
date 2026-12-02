"""Steered sequences (collective rotations break the charge blocks): matrix-free svds (m modes) of C = Kh^-1 B Kh^-1
(svd_sup machinery), h_kept(x) = sum_{1<=k<m} (s_k/s0)|u_k|^2/|u_0|^2 maximised (slice grid + random + local opt);
tail bound at the argmax  (s_{m-1}/s0) |Kh Phi|^2/|u_0|^2  reported separately.  NUMERIC estimate only."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import svd_sup as SS
from scipy.sparse.linalg import LinearOperator, svds
from scipy.optimize import minimize
spec = json.loads(open(sys.argv[1]).read()); m = int(sys.argv[3]); outs = []
for nm, tr in spec.items():
    t = time.time(); traj = [((float(a), float(b)), (r if r is None else (r[0], r[1]))) for (a, b), r in tr]; ops = SS.C_ops(traj)
    A = LinearOperator((SS.n, SS.n), matvec=lambda v: SS.apply(ops, v), rmatvec=lambda v: SS.apply(ops, v, True), dtype=complex)
    U, s, Vh = svds(A, k=m, tol=1e-9); o = np.argsort(-s); s, U, V = s[o], U[:, o], Vh[o].conj().T
    res = {}
    for side, W in (('U', U), ('V', V.conj())):
        Wt = (SS.kh[:, None] * W).reshape((SS.d,) * 4 + (m,)); r = s / s[0]
        def hk(Q):
            Q = np.atleast_2d(Q); out = []; tl = []
            for i in range(0, len(Q), 150):
                v = SS.FP.vals(Wt, Q[i:i + 150].reshape(-1, 4, 4)); a0 = np.abs(v[:, 0]) ** 2
                out.append((np.abs(v[:, 1:]) ** 2 @ r[1:]) / a0); tl.append(r[-1] * SS.KPHI2 / a0)
            return np.concatenate(out), np.concatenate(tl)
        S = SS.slice_pts(20); R = np.random.default_rng(4).normal(size=(1500, 16)); hS = hk(S)[0]; hR = hk(R)[0]; best = (-1, None)
        for x0 in [S[i] for i in np.argsort(-hS)[:4]] + [R[i] for i in np.argsort(-hR)[:6]]:
            rr = minimize(lambda q: -hk(q[None])[0][0], x0, method='L-BFGS-B')
            if -rr.fun > best[0]: best = (-rr.fun, rr.x)
        tl = float(hk(best[1][None])[1][0]); q = best[1].reshape(4, 4); q = q / np.linalg.norm(q, axis=1)[:, None]
        res[side] = dict(argmax=q.tolist(), H_kept=float(best[0]), tail_at_argmax=tl, slice_grid=float(hS.max()), random=float(hR.max()), dist_slice=float(np.abs(q[:, :2]).max()))
    e = np.sqrt((res['U']['H_kept'] + res['U']['tail_at_argmax']) * (res['V']['H_kept'] + res['V']['tail_at_argmax']))
    out = dict(name=nm, m=m, s_ratio_tail=float(s[-1] / s[0]), sides=res, Delta_CS_est=float(4 * np.arctanh(e)) if e < 1 else None, secs=time.time() - t)
    print(json.dumps(out), flush=True); outs.append(out); json.dump(outs, open(f'results/steer_{sys.argv[2]}.json', 'w'), indent=1)
SS.res('end')
