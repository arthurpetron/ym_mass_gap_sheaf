"""A12 item 3 proxy: sampled Hilbert diameter Delta of the S=2 slice kernel vs 4 artanh(sup h_e) (Perron, e_opt). NUMERIC (lower bound on Delta)."""
import numpy as np, sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common11 import *
from scipy.optimize import minimize
Xt, tail = load('ex9149'); m = Xt.shape[-1]
def Uall(q): return np.concatenate([U(Xt, q[i:i + 200]) for i in range(0, len(q), 200)])
q = np.concatenate([haar(np.random.default_rng(21), 1500), np.load(os.path.join(HERE, '..', 'a11', 'results_qstar_ex9149.npy'))])
u = Uall(q); B = np.real(u @ u.conj().T); L = np.log(B)
def logcr_max(L):
    best = -1; arg = None
    for i in range(L.shape[0]):
        dd = L[i][None, :] - L; v = dd.max(1) + (-dd).max(1); k = np.argmax(v)
        if v[k] > best: best = v[k]; arg = (i, int(k))
    return best, arg
D0, (i, k) = logcr_max(L)
# local ascent of the 4-point log cross-ratio from the best quadruple
dd = L[i][None, :] - L; j1 = int(np.argmax(dd[k])); j2 = int(np.argmin(dd[k]))
def lcr(t):
    Q = q[[i, k, j1, j2]].copy(); Q = qmul(Q, qexp(t.reshape(4, 3, 3))); uu = U(Xt, Q); Bq = np.real(uu @ uu.conj().T)
    x, xp, y, yp = 0, 1, 2, 3
    return -(np.log(Bq[x, y]) + np.log(Bq[xp, yp]) - np.log(Bq[x, yp]) - np.log(Bq[xp, y]))
v0 = -lcr(np.zeros(36)); r = minimize(lcr, np.zeros(36), method='BFGS', options=dict(maxiter=300))
out = dict(n=len(q), Delta_sample_grid=float(D0), Delta_quad_start=float(v0), Delta_local=float(-r.fun), perron_bound=float(4 * np.arctanh(0.7102586)), eopt_bound=float(4 * np.arctanh(0.6001271)), res=res('delta'))
print(json.dumps(out, indent=1)); json.dump(out, open(os.path.join(HERE, 'delta_sample.json'), 'w'), indent=1)
