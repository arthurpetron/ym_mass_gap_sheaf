"""A11 item 2: optimal free vector e (S=2 ex, psi=0 slice).  max_e min_x <e, f_x>, f_x = F(x,.)/|F(x,.)| in R^{2m} (Re/Im of the
mode values; B(x,x) = sum|u_k|^2 + tail).  = distance from 0 to conv{f_x} (min-norm point, NNLS), with cutting planes (local max of h_e).
NUMERIC.  sup h_e = 1/t^2 - 1 (on the sample set; the refinement maximises h_e locally)."""
import numpy as np, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common11 import *
from scipy.optimize import nnls, minimize
Xt, tail = load('ex9149'); m = Xt.shape[-1]; rng = np.random.default_rng(4)
def feats(q):
    u = np.concatenate([U(Xt, q[i:i + 200]) for i in range(0, len(q), 200)]); B = np.sum(np.abs(u) ** 2, 1) + tail
    return np.concatenate([u.real, u.imag], 1) / np.sqrt(B)[:, None]
def he(e, q):
    f = feats(q); t = f @ e; return 1 / t ** 2 - 1
Q = np.concatenate([haar(rng, 4000), np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_qstar_ex9149.npy'))])
eP = np.zeros(2 * m); eP[0] = 1.0
out = dict(perron_sup_h_sample=float(he(eP, Q).max()))
def minnorm(F):
    Mbig = 1e3; A = np.vstack([F.T, Mbig * np.ones(len(F))]); b = np.zeros(F.shape[1] + 1); b[-1] = Mbig
    lam, _ = nnls(A, b, maxiter=50 * len(F)); w = F.T @ lam; return w / np.linalg.norm(w), np.linalg.norm(w)
def localmax(e, q0):
    def nf(t, c): return -np.log1p(he(e, qmul(c[None], qexp(t.reshape(1, 3, 3))))[0])
    best = []
    for c in q0:
        r = minimize(nf, np.zeros(9), args=(c,), method='BFGS', options=dict(maxiter=200)); best.append((np.expm1(-r.fun), qmul(c[None], qexp(r.x.reshape(1, 3, 3)))[0]))
    return best
hist = []
for rnd in range(6):
    F = feats(Q); e, t = minnorm(F); hs = he(e, Q)
    top = Q[np.argsort(-hs)[:12]]; lm = localmax(e, top); newq = np.array([b[1] for b in lm]); hl = max(b[0] for b in lm)
    hist.append(dict(round=rnd, nsamp=len(Q), t=float(t), sup_h_samples=float(1 / t ** 2 - 1), sup_h_localmax=float(hl), Delta_bound=float(4 * np.arctanh(min(hl, 0.999999)))))
    print(json.dumps(hist[-1]), flush=True)
    Q = np.concatenate([Q, newq, haar(rng, 500)])
out['rounds'] = hist; out['perron_sup_h_localmax'] = 0.7102586047025093; out['e_overlap_with_perron'] = float(abs(e[0]))
F = feats(haar(np.random.default_rng(99), 20000)); out['check_h_e_opt_fresh20000'] = float((1 / (F @ e) ** 2 - 1).max()); out['check_h_perron_fresh20000'] = float((1 / F[:, 0] ** 2 - 1).max())
out['res'] = res('opt_e'); print(json.dumps(out, indent=1)); json.dump(out, open('opt_e.json', 'w'), indent=1); np.save('opt_e_vec.npy', e)
