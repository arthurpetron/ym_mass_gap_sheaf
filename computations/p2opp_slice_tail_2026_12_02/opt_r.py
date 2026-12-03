"""S(r) = sup h over links 1,2,3 in SU(2) with link 0 gauge-fixed at q(r) = (r, 0, sqrt(1-r^2), 0) (r = |q0 + i q1|; r = 0 is the slice).
Also T(delta) = sup h over configs with ALL links at r_i >= delta.  Multistart L-BFGS with batched central-difference gradients.
NUMERIC lower bounds on sups (local optimisation)."""
import numpy as np, sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from scipy.optimize import minimize
a, b = 0.0, 0.0; th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-7); res('kern')
def hq(Q): return K.h(Q.reshape(-1, 16))[0]
t = time.time(); rng = np.random.default_rng(0); Qt = rng.normal(size=(2000, 4, 4)); Qt /= np.linalg.norm(Qt, axis=2)[:, :, None]; hq(Qt); print('2000 evals', time.time() - t, flush=True)
def rfun(q): return np.hypot(q[..., 0], q[..., 1])
def mk(p, q0):
    Q = np.empty(p.shape[:-1] + (4, 4)); Q[..., 0, :] = q0; Q[..., 1:, :] = p.reshape(p.shape[:-1] + (3, 4))
    return Q / np.linalg.norm(Q, axis=-1)[..., None]
def fg(p, q0, pen=None):
    e = 1e-6; P = np.vstack([p, p + e * np.eye(12), p - e * np.eye(12)]); Q = mk(P, q0); H = hq(Q)
    if pen is not None: H = H - pen(Q)
    return -H[0], -(H[1:13] - H[13:]) / (2 * e)
mode = sys.argv[1]; out = {}
if mode == 'S':
    for r in [float(x) for x in sys.argv[2].split(',')]:
        q0 = np.array([r, 0, np.sqrt(1 - r * r), 0]); best = -1; bx = None
        P0 = rng.normal(size=(4000, 12)); H0 = hq(mk(P0, q0)); starts = P0[np.argsort(-H0)[:12]]
        for p in starts:
            o = minimize(fg, p, args=(q0,), jac=True, method='L-BFGS-B', options=dict(maxiter=300))
            if -o.fun > best: best = -o.fun; bx = mk(o.x, q0)
        out[r] = dict(S=best, x=bx.tolist(), rmin=float(rfun(bx).min())); print('r', r, 'S', best, 'r_i at argmax', rfun(bx).round(4).tolist(), flush=True); res(f'r{r}')
elif mode == 'T':
    for dl in [float(x) for x in sys.argv[2].split(',')]:
        pen = lambda Q: 1e3 * np.sum(np.maximum(dl - rfun(Q), 0) ** 2, axis=-1)
        best = -1; bx = None; P0 = rng.normal(size=(6000, 16)); Q0 = P0.reshape(-1, 4, 4); Q0 = Q0 / np.linalg.norm(Q0, axis=2)[:, :, None]
        ok = rfun(Q0).min(1) >= dl; H0 = np.where(ok, hq(Q0), -1); starts = P0[np.argsort(-H0)[:12]]
        def fg4(p):
            e = 1e-6; P = np.vstack([p, p + e * np.eye(16), p - e * np.eye(16)]); Q = P.reshape(-1, 4, 4); Q = Q / np.linalg.norm(Q, axis=2)[:, :, None]
            H = hq(Q) - pen(Q); return -H[0], -(H[1:17] - H[17:]) / (2 * e)
        for p in starts:
            o = minimize(fg4, p, jac=True, method='L-BFGS-B', options=dict(maxiter=300)); Q = o.x.reshape(4, 4); Q = Q / np.linalg.norm(Q, axis=1)[:, None]
            hv = float(hq(Q[None])[0])
            if rfun(Q).min() >= dl - 1e-3 and hv > best: best = hv; bx = Q
        out[dl] = dict(T=best, x=None if bx is None else bx.tolist()); print('delta', dl, 'T', best, 'r_i', None if bx is None else rfun(bx).round(4).tolist(), flush=True); res(f'd{dl}')
json.dump(out, open(f'results/opt_{mode}_{sys.argv[2]}.json', 'w'), indent=1)
