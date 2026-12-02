"""(D) numerical truncation check: kernel B_S(x_i, y_j) = Phi_S(x)^T K (M K)^7 conj Phi_S(y) for S = 2 and S = 3 at a fixed point set
(slice maximisers of h, the 2-point minimiser of Btilde, random points); compare entries and the sampled 4-point Delta.  NUMERIC."""
import numpy as np, sys, json, time
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H, H + '/..', H + '/../traj']
from p2opp_net import P2, res
from dmat import phi
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import logcr_max
def q2m(q): a, b, c, dd = q; return np.array([[a + 1j * b, -c + 1j * dd], [c + 1j * dd, a - 1j * b]])
o = json.load(open('results/opt_h_c.json')); th = tuple(o['th'])
xs = np.array(o['argmax']); z = np.array(o['argmin']); pts = [xs, z[:16].reshape(4, 4), z[16:].reshape(4, 4)]
rng = np.random.default_rng(9)
for k in range(2):     # collective rotations of the argmax (charge partners)
    al = rng.uniform(0, 2 * np.pi); g = np.array([np.cos(al), np.sin(al), 0, 0])
    pts.append(np.array([[q[0] * g[0] - q[1] * g[1], q[0] * g[1] + q[1] * g[0], q[2] * g[0] - q[3] * g[1], q[2] * g[1] + q[3] * g[0]] for q in xs]))
for k in range(1): q = rng.normal(size=(4, 4)); pts.append(q / np.linalg.norm(q, axis=1)[:, None])
out = {}
for S in (2, 3):
    t = time.time(); P = P2(S); d = P.d
    def Phi4(pt):
        v = phi(S, q2m(pt[0]))
        for k in range(1, 4): v = np.kron(v, phi(S, q2m(pt[k])))
        return v
    PX = np.array([Phi4(p) for p in pts]); Kd = (P.net.w ** P.net.diagK)[..., None]; P.setM(*th); cols = []
    bs = 4 if S == 2 else 1
    for c0 in range(0, len(pts), bs):
        X = PX[c0:c0 + bs].conj().T.reshape((d,) * 4 + (-1,)) * Kd
        for j in range(7): X = P.M(X) * Kd
        cols.append(PX @ X.reshape(d ** 4, -1)); del X
        print('  S', S, 'col', c0, 'cpu', time.process_time(), flush=True); np.save(f'results/trunc_cols_S{S}.npy', np.real(np.concatenate(cols, 1)))
    B = np.real(np.concatenate(cols, 1))
    out[S] = B; print('S', S, 'secs', time.time() - t, 'min B', B.min(), flush=True); res(f'S{S}')
B2, B3 = out[2], out[3]
rel = np.abs(B3 / B2 - 1)
print('max |B3/B2 - 1| =', rel.max(), ' median', np.median(rel))
for S, B in out.items():
    if B.min() > 0: print('S', S, 'sampled 4-pt Delta on this set', logcr_max(np.log(B))[0])
json.dump(dict(th=th, B2=B2.tolist(), B3=B3.tolist(), max_rel=float(rel.max())), open('results/trunc_check.json', 'w'))
