"""(2) Second-order structure of h around the off-diagonal slice (S=2, static twist).  Transverse coordinates: the q0,q1
components of each link (8 real; slice = {all zero}).  By the involution iota (alpha -> -alpha) h is even in them, so the slice
is critical; here: transverse Hessian H_T(phi) (8x8, finite differences, eps=1e-3) at every point of a 12^3 slice grid, and its
largest eigenvalue; plus h(phi, t*v) along the top-eigenvector out to t = 1 (normal exponential map) at the worst point.  NUMERIC."""
import numpy as np, sys, json
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
a, b, tag = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
K = Kern([(np.pi / 2 + a, np.pi / 2 + b)] * 7)
def hv(Q): hh, tl, u2 = K.h(Q.reshape(-1, 16)); return hh
S = slice_pts(12)                                  # (N,4,4)
E = []
for l in range(4):
    for c in range(2): e = np.zeros((4, 4)); e[l, c] = 1; E.append(e)
E = np.array(E); eps = 1e-3
def at(base, v):                                    # normal exponential map: z_a -> cos|v_a| z_a + sin|v_a| v_a/|v_a|
    out = base.copy()
    nv = np.linalg.norm(v, axis=-1, keepdims=True); out = np.cos(nv) * base + np.where(nv > 0, np.sin(nv) / np.where(nv > 0, nv, 1), 1) * v
    return out
h0 = hv(S); Hs = np.zeros((len(S), 8, 8))
for i in range(8):
    for j in range(i, 8):
        vals = [hv(at(S, (si * E[i] + sj * E[j])[None] * eps)) for si, sj in ((1, 1), (1, -1), (-1, 1), (-1, -1))]
        Hs[:, i, j] = Hs[:, j, i] = (vals[0] - vals[1] - vals[2] + vals[3]) / (4 * eps ** 2) if i != j else (hv(at(S, E[i][None] * eps)) + hv(at(S, -E[i][None] * eps)) - 2 * h0) / eps ** 2
ev = np.linalg.eigvalsh(Hs); top = ev[:, -1]
k = np.argmax(top); kmax = np.argmax(h0)
print('max over slice grid of top transverse Hessian eigenvalue:', top.max(), 'at h0 =', h0[k], '; at slice argmax (h0 =', h0[kmax], ') eigenvalues', np.round(ev[kmax], 4))
# global along the worst direction(s) from the slice argmax: t up to pi/2 (reaches the diagonal complement)
w, V = np.linalg.eigh(Hs[kmax]); ts = np.linspace(0, np.pi / 2, 31); prof = {}
for m in (7, 0):
    v = V[:, m].reshape(4, 2); vv = np.zeros((4, 4)); vv[:, :2] = v
    prof[int(m)] = [float(hv(at(S[kmax], vv[None] * t))[0]) for t in ts]
print('profile along top-eig direction (t=0..pi/2):', np.round(prof[7], 4)); print('along bottom-eig:', np.round(prof[0], 4))
json.dump(dict(tag=tag, top_eig_max=float(top.max()), top_eig_at=float(h0[k]), eig_at_argmax=ev[kmax].tolist(), H_slice_grid=float(h0.max()), profile_top=prof[7], profile_bottom=prof[0]), open(f'results/hess_{tag}.json', 'w'))
res('end')
