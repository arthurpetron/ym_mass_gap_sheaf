"""A11 item 1/2 (S=2 ex model, psi=0 slice, centre twist): landscape of f = log(1+h) over SU(2)^3. NUMERIC (float)."""
import numpy as np, json, sys
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common11 import *
from scipy.optimize import minimize
tag = sys.argv[1] if len(sys.argv) > 1 else 'ex9149'
Xt, tail = load(tag); m = Xt.shape[-1]; rng = np.random.default_rng(1)
out = dict(tag=tag, m=int(m), tail=tail)
# 1. Haar sample
N = 40000; q = haar(rng, N); h, u = hval(Xt, tail, q)
out['phase_u0_maxabs_imag_over_abs'] = float(np.max(np.abs(u[:, 0].imag) / np.abs(u[:, 0])))
u0 = u[:, 0].real; out['u0_sign_min'] = float(u0.min()); out['u0_max_over_min'] = float(np.abs(u0).max() / np.abs(u0).min())
out['h_haar'] = dict(max=float(h.max()), mean=float(h.mean()), q50=float(np.quantile(h, .5)), q90=float(np.quantile(h, .9)), q99=float(np.quantile(h, .99)), q999=float(np.quantile(h, .999)))
print(json.dumps(out), flush=True)
# 2. local maximisation of h from the top 30 Haar points
def negf(t, c):
    qq = qmul(c[None], qexp(t.reshape(1, 3, 3))); return -np.log1p(hval(Xt, tail, qq)[0][0])
top = np.argsort(-h)[:30]; best = []
for i in top:
    c = q[i]; r = minimize(negf, np.zeros(9), args=(c,), method='BFGS', options=dict(gtol=1e-9, maxiter=400))
    qq = qmul(c[None], qexp(r.x.reshape(1, 3, 3)))[0]; best.append((float(np.expm1(-r.fun)), qq))
best.sort(key=lambda z: -z[0]); out['h_localmax_top'] = [b[0] for b in best[:8]]; hstar, qstar = best[0]
np.save('results_qstar_%s.npy' % tag, np.array([b[1] for b in best]))
print('sup h (local max)', hstar, flush=True)
# 3. gradient / Hessian of f = log(1+h) in right-invariant coordinates x_a exp(t_a) (|t| = geodesic length on S^3)
def fgrid(c, T):
    qq = qmul(c[None], qexp(T.reshape(-1, 3, 3))); return np.log1p(hval(Xt, tail, qq)[0])
E = np.eye(9); eps = 1e-4
def grad_hess(c):
    f0 = fgrid(c[None][0], np.zeros((1, 9)))[0]
    P = np.concatenate([eps * E, -eps * E]); fp = fgrid(c, P); g = (fp[:9] - fp[9:]) / (2 * eps)
    H = np.zeros((9, 9)); hd = 1e-3
    for i in range(9):
        for j in range(i, 9):
            T = np.array([hd*(E[i]+E[j]), hd*(E[i]-E[j]), hd*(-E[i]+E[j]), -hd*(E[i]+E[j])]); v = fgrid(c, T)
            H[i, j] = H[j, i] = (v[0] - v[1] - v[2] + v[3]) / (4 * hd * hd)
    return f0, g, H
M = 1500; idx = rng.choice(N, M, replace=False); G = []; Hn = []; F0 = []
for i in idx:
    f0, g, H = grad_hess(q[i]); F0.append(f0); G.append(np.linalg.norm(g)); Hn.append(np.abs(np.linalg.eigvalsh(H)).max())
F0 = np.array(F0); G = np.array(G); Hn = np.array(Hn)
cmax = np.log1p(0.9149); marg = cmax - F0
out['grad_f'] = dict(mean=float(G.mean()), q50=float(np.median(G)), q90=float(np.quantile(G, .9)), max=float(G.max()))
out['hess_f_opnorm'] = dict(mean=float(Hn.mean()), q50=float(np.median(Hn)), q90=float(np.quantile(Hn, .9)), max=float(Hn.max()))
out['margin_f_c9149'] = dict(min=float(marg.min()), q50=float(np.median(marg)))
f0, g, H = grad_hess(qstar); out['at_argmax'] = dict(h=hstar, grad=float(np.linalg.norm(g)), hess_eigs=[float(x) for x in np.linalg.eigvalsh(H)])
# 4. box-count model (anisotropic boxes: thin along grad f, Hessian-limited across), per Haar point, c = 0.9149 and 0.715
def count(cc):
    mg = np.log1p(cc) - F0; mg = np.maximum(mg, 1e-12)
    d_par = mg / np.maximum(G, 1e-12); d_perp = np.sqrt(2 * mg / np.maximum(Hn, 1e-12))
    d_par = np.minimum(d_par, d_perp)            # second-order also limits the thin direction
    vol_box = (2 * d_par) * (2 * d_perp) ** 8    # Euclidean 9-cube volume in t-coordinates ~ Haar volume locally
    iso = (2 * np.minimum(d_par, d_perp)) ** 9   # isotropic first/second-order (no anisotropy)
    lip = (2 * mg / (np.sqrt(9) * G.max())) ** 9 # global-Lipschitz cubes
    V = (2 * np.pi ** 2) ** 3
    return dict(c=cc, aniso=float(V * np.mean(1 / vol_box)), iso=float(V * np.mean(1 / iso)), lip_global=float(V * np.mean(1 / lip)))
out['box_count_model'] = [count(0.9149), count(0.80), count(0.715)]
out['res'] = res('landscape'); print(json.dumps(out, indent=1))
json.dump(out, open('landscape_%s.json' % tag, 'w'), indent=1)
