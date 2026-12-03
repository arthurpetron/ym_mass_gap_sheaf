"""NUMERIC: Lambda_h = sup over SU(2)^4 of |grad_{link 0} h| (S^3 geodesic units), multistart Powell from the largest of 3000 samples
and from near-minimal-D samples.  Also sup |d h/d psi| along the gauge-fixed circle q(psi) = (sin psi, 0, cos psi, 0)."""
import numpy as np, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from scipy.optimize import minimize
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); res('kern')
def nrm(Q): return Q / np.linalg.norm(Q, axis=-1)[..., None]
def hh(Q): return K.h(Q.reshape(-1, 16))[0]
def gradh(Q):
    q = Q[:, 0]; e = 1e-6; B = np.eye(4)[None] - q[:, :, None] * q[:, None, :]; g = []
    for k in range(4):
        Qp = Q.copy(); Qm = Q.copy(); Qp[:, 0] = nrm(q + e * B[:, :, k]); Qm[:, 0] = nrm(q - e * B[:, :, k]); g.append((hh(Qp) - hh(Qm)) / (2 * e))
    return np.sqrt(np.sum(np.array(g) ** 2, 0))
rng = np.random.default_rng(11); Q = nrm(rng.normal(size=(4000, 4, 4))); G = gradh(Q); h0 = hh(Q)
print('sample max |grad_0 h|', G.max(), 'at h', h0[np.argmax(G)], flush=True)
best = 0; bx = None
for p in Q[np.argsort(-G)[:8]]:
    o = minimize(lambda x: -gradh(nrm(x.reshape(1, 4, 4)))[0], p.ravel(), method='Powell', options=dict(maxfev=2500, xtol=1e-4, ftol=1e-7))
    if -o.fun > best: best = -o.fun; bx = nrm(o.x.reshape(4, 4))
r = np.hypot(bx[:, 0], bx[:, 1]); hb, tl, ub = K.h(bx.reshape(1, 16))
print('optimised Lambda_h', best, 'r_i', r.round(3), 'h', hb, 'u2', ub, flush=True)
# psi-derivative along the circle with the other links optimised (sup over x of |dh/dpsi|) — Lambda_psi <= Lambda_h
def dpsi(p, ps):
    e = 1e-6; Q = np.empty((2, 4, 4)); Q[:, 1:] = nrm(p.reshape(3, 4))
    for i, s in enumerate((ps + e, ps - e)): Q[i, 0] = [np.sin(s), 0, np.cos(s), 0]
    H = hh(Q); return (H[0] - H[1]) / (2 * e)
bp = 0
for ps in np.linspace(0.05, 1.5, 6):
    for p in rng.normal(size=(4, 12)):
        o = minimize(lambda x: -abs(dpsi(x, ps)), p, method='Powell', options=dict(maxfev=1500, xtol=1e-4, ftol=1e-7)); bp = max(bp, -o.fun)
print('sup |dh/dpsi| (multistart)', bp, flush=True)
json.dump(dict(Lambda_h=best, argmax_r=r.tolist(), argmax_h=float(hb[0]), argmax_u2=float(ub[0]), sup_dh_dpsi=bp, sample_max=float(G.max())),
          open('results/lip_h.json', 'w'), indent=1); res('end')
