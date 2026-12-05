"""(T0) Kernel-level effect of the compression gap at the trunc_check point set (+ extra random points): B(x,y) = Phi(x)^T K (M K)^7 conj Phi(y)
for M = M_t (code) and M = M_ex (exact compression, S'=4).  Ratios and sampled 4-point Delta.  NUMERIC."""
import numpy as np, sys, json, itertools
sys.argv = [sys.argv[0], '4', '1']
exec(open('mgap.py').read().split('P = P2(S)')[0])            # defines Mex (S'=4), pair mats
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H, H + '/..', H + '/../traj']
from p2opp_net import P2
from dmat import phi
P = P2(2); P.setM(t0, t1); Kd = (w ** P.net.diagK).reshape((d,) * 4)
def q2m(q): a, b, c, dd = q; return np.array([[a + 1j * b, -c + 1j * dd], [c + 1j * dd, a - 1j * b]])
o = json.load(open('/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01/results/opt_h_c.json'))
xs = np.array(o['argmax']); z = np.array(o['argmin']); pts = [xs, z[:16].reshape(4, 4), z[16:].reshape(4, 4)]
rng = np.random.default_rng(9)
for k in range(2):
    al = rng.uniform(0, 2 * np.pi); g = np.array([np.cos(al), np.sin(al), 0, 0])
    pts.append(np.array([[q[0] * g[0] - q[1] * g[1], q[0] * g[1] + q[1] * g[0], q[2] * g[0] - q[3] * g[1], q[2] * g[1] + q[3] * g[0]] for q in xs]))
for k in range(5): q = rng.normal(size=(4, 4)); pts.append(q / np.linalg.norm(q, axis=1)[:, None])
def Phi4(pt):
    v = phi(2, q2m(pt[0] / np.linalg.norm(pt[0])))
    for k in range(1, 4): v = np.kron(v, phi(2, q2m(pt[k] / np.linalg.norm(pt[k]))))
    return v
PX = np.array([Phi4(p) for p in pts])
def kern(M):
    cols = []
    for v in PX:
        X = v.conj().reshape((d,) * 4) * Kd
        for j in range(7): X = M(X) * Kd
        cols.append(PX @ X.ravel())
    return np.real(np.array(cols).T)
Bt = kern(P.M); Be = kern(Mex)
ref = json.load(open('/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01/results/trunc_check.json'))
chk = float(np.abs(Bt[:6, :6] - np.array(ref['B2'])).max() / np.abs(np.array(ref['B2'])).max())
def delta(B):
    n = len(B); best = 0
    for x, xp, y, yp in itertools.product(range(n), repeat=4):
        if x == xp or y == yp: continue
        v = np.log(B[x, y] * B[xp, yp] / (B[x, yp] * B[xp, y])); best = max(best, v)
    return best
R = Be / Bt
out = dict(check_vs_trunc_check_B2=chk, ratio_ex_over_t_min=float(R.min()), ratio_max=float(R.max()),
           ratio_spread_max_over_min=float(R.max() / R.min()), lam_ratio_7=float((2.6477893 / 2.6235244) ** 7),
           delta4pt_t=delta(Bt), delta4pt_ex=delta(Be), delta4pt_S3_trunc_check=delta(np.array(ref['B3'])), delta4pt_S2_trunc_check=delta(np.array(ref['B2'])))
print(json.dumps(out, indent=1)); json.dump(out, open('mgap_kernel.json', 'w'), indent=1)
