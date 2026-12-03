"""NUMERIC: (i) min D = |u0|^2 over SU(2)^4 samples; (ii) Lipschitz constant of g_c = c D - N (= D (c - h) - tail term) and of h with
respect to moving ONE link (geodesic speed 1 in SU(2) ~ S^3), maximised by multistart; (iii) same restricted to configs near the
slice (that link at r <= 0.3).  Used to size a tube around 'one link on the slice' covered by the k=3 certificate."""
import numpy as np, sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from scipy.optimize import minimize
th = (np.pi / 2, np.pi / 2); K = Kern([th] * 7, cut=1e-7); res('kern'); c = float(sys.argv[1]) if len(sys.argv) > 1 else 0.9178
def ev(Q):
    h, tl, u2 = K.h(Q.reshape(-1, 16)); return h, u2
def nrm(Q): return Q / np.linalg.norm(Q, axis=-1)[..., None]
def grads(Q, link):
    """|grad| of g and h wrt link `link` (tangent space of S^3 at q, orthonormal frame), central differences."""
    q = Q[:, link]; e = 1e-6; B = np.eye(4)[None] - q[:, :, None] * q[:, None, :]          # projector rows
    gg = []; hh = []; h0, u0 = ev(Q)
    for k in range(4):
        dq = B[:, :, k]; Qp = Q.copy(); Qm = Q.copy(); Qp[:, link] = nrm(q + e * dq); Qm[:, link] = nrm(q - e * dq)
        hp, up = ev(Qp); hm, um = ev(Qm); gp = up * (c - hp); gm = um * (c - hm)
        gg.append((gp - gm) / (2 * e)); hh.append((hp - hm) / (2 * e))
    return np.sqrt(np.sum(np.array(gg) ** 2, 0)), np.sqrt(np.sum(np.array(hh) ** 2, 0)), h0, u0
rng = np.random.default_rng(5); t = time.time()
Q = nrm(rng.normal(size=(3000, 4, 4))); h0, u0 = ev(Q); print('3000 evals', time.time() - t, 'min u2 sample', u0.min(), 'max u2', u0.max(), 'max h', h0.max(), flush=True)
out = dict(c=c, min_u2_sample=float(u0.min()), max_u2_sample=float(u0.max()))
G, Hh, _, _ = grads(Q[:1500], 0); out['grad_g_sample_max'] = float(G.max()); out['grad_h_sample_max'] = float(Hh.max())
print('random: max |grad_0 g|', G.max(), 'max |grad_0 h|', Hh.max(), flush=True)
# maximise |grad_0 g| by multistart (Nelder-Mead-free: L-BFGS on finite-difference objective in 16 params)
def negG(p, link=0):
    Qx = nrm(p.reshape(1, 4, 4)); return -grads(Qx, link)[0][0]
best = 0; bx = None
for p in Q[np.argsort(-G)[:6]].reshape(6, 16):
    o = minimize(negG, p, method='Powell', options=dict(maxfev=1500, xtol=1e-4, ftol=1e-6))
    if -o.fun > best: best = -o.fun; bx = nrm(o.x.reshape(4, 4))
r = np.hypot(bx[:, 0], bx[:, 1]); out['grad_g_opt_max'] = float(best); out['argmax_r'] = r.tolist(); hb, ub = ev(bx[None])
out['argmax_h_u2'] = [float(hb[0]), float(ub[0])]; print('optimised max |grad_0 g|', best, 'r_i', r.round(3), 'h,u2', hb, ub, flush=True)
# h-gradient near the top level set: among samples with h > 0.5
m = h0[:1500] > 0.5; out['grad_h_max_given_h_gt_0.5'] = float(Hh[m].max()) if m.any() else None
json.dump(out, open(f'results/lip_g_{c}.json', 'w'), indent=1); res('end')
