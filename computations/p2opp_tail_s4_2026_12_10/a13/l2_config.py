"""A13: averaged (L^2) transport constant for Lemma P' — numeric configuration search (NOT rigorous).
Var_mu(a) <= E_P[g^2] <= sup over conditionals of E[g^2 | rest], where the conditional density of u = u_0^1 given everything else is
  k_4(d(x0,u)) k_4(d(u,c1)) k(d(u,c2)) k(d(u,c3))   (temporal k_4 in, temporal k_4 out, two spatial plaquettes; c_j free),
g = (log k_4)'(d(x0,u)) * d/dt d(x0(t),u)  (unit-speed direction i).  L2*^2 := sup_{c1,c2,c3} E[g^2].  Pointwise sup is L_4^2.
Quadrature: theta midpoints (NT) x Fibonacci sphere (NS), weight sin^2 theta.  Search: random starts + Nelder-Mead over 9 params."""
import numpy as np, json, time, resource, sys
from scipy.optimize import minimize
w = 0.779; NT, NS = 140, 1200
def kser(x, S):
    U0 = np.ones_like(x); U1 = 2 * x; K = U0 + 2 * w ** 3 * U1; D0 = np.zeros_like(x); D1 = 2 * np.ones_like(x); Kx = 2 * w ** 3 * D1
    for s in range(2, S + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0; c = (s + 1) * w ** (s * (s + 2)); K = K + c * U2; Kx = Kx + c * D2; U0, U1, D0, D1 = U1, U2, D1, D2
    return K, Kx
th = (np.arange(NT) + 0.5) * np.pi / NT
i = np.arange(NS) + 0.5; zc = 1 - 2 * i / NS; ph = np.pi * (1 + 5 ** 0.5) * i; n = np.stack([np.sqrt(1 - zc ** 2) * np.cos(ph), np.sqrt(1 - zc ** 2) * np.sin(ph), zc], 1)
TH, NI = np.meshgrid(th, np.arange(NS), indexing='ij'); TH = TH.ravel(); NN = n[NI.ravel()]
P = np.column_stack([np.cos(TH), np.sin(TH)[:, None] * NN])   # u = (cos th, sin th n), x0 = 1, direction i = n[0]
W = np.sin(TH) ** 2
K4, K4x = kser(np.cos(TH), 4); lk = -np.sin(TH) * K4x / K4
MODE = sys.argv[2] if len(sys.argv) > 2 else 'dir'
g2 = lk ** 2 * (NN[:, 0] ** 2 if MODE == 'dir' else 1.0)   # d theta/dt = -n_x along exp(t i); 'rad' drops the direction factor (bound |n_x| <= 1)
def cen(v):
    v = np.asarray(v); r = np.linalg.norm(v); return np.r_[np.cos(r), (np.sin(r) / r if r > 1e-12 else 1.0) * v]
def logk_at(c, S):
    x = np.clip(P @ c, -1, 1); K, _ = kser(x, S); return np.log(np.maximum(K, 1e-300))
def Q(p):
    lw = np.log(K4) + logk_at(cen(p[0:3]), 4) + logk_at(cen(p[3:6]), 30) + logk_at(cen(p[6:9]), 30)
    lw -= lw.max(); m = W * np.exp(lw); return (m * g2).sum() / m.sum()
rng = np.random.default_rng(0); best = (0, None); t0 = time.time(); log = []
# structured starts: all centres at theta* along +-i, and at the antipode
starts = [np.r_[np.array([a, 0, 0]) * 1, np.array([a, 0, 0]), np.array([a, 0, 0])] for a in (1.6, 2.0, 2.34, 2.6, 3.0)]
starts += [rng.uniform(-1, 1, 9) * 3.0 for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 12)]
for s in starts:
    r = minimize(lambda p: -Q(p), s, method='Nelder-Mead', options=dict(maxiter=600, xatol=1e-3, fatol=1e-6))
    log.append(dict(start=list(map(float, s[:3])), val=float(-r.fun), sqrt=float(np.sqrt(-r.fun))))
    if -r.fun > best[0]: best = (-r.fun, r.x)
    print(log[-1], 't=%.0f' % (time.time() - t0), flush=True)
# reference values
haar = (W * K4 * g2).sum() / (W * K4).sum()
out = dict(mode=MODE, L2_star_numeric=float(np.sqrt(best[0])), best_params=list(map(float, best[1])), Haar_weight_sqrtE=float(np.sqrt(haar)),
           pointwise_L4_grid=float(np.abs(lk).max()), runs=log, NT=NT, NS=NS)
r = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(out, open(__file__.replace('.py', '' if MODE == 'dir' else '_rad') .replace('l2_config', 'l2_config') + ('.json' if MODE == 'dir' else '.json'), 'w'), indent=1); print({k: v for k, v in out.items() if k != 'runs'})
