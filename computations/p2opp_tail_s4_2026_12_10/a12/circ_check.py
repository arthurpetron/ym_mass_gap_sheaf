"""A12 item 3: NUMERIC.  sup of h_e for e = e_opt_inv (certified at c = 0.62 on link0 = j only) over the whole psi = 0 circle
link0 = j e^{-2ia} (anti-diagonal collective U(1)), using u_k(g x) = e^{i n_k 2a} u_k(x) (charges from inv_modes.py, diagonal to 4e-12).
Equivalently h_{e_a} on the link0 = j slice with zeta_a = zeta * e^{i n 2a}."""
import numpy as np, sys, os, json
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from common11 import *
from scipy.optimize import minimize
Xt, tail = load('ex9149'); m = Xt.shape[-1]; MI = np.load(os.path.join(H, 'modeinfo.npz')); sel = np.flatnonzero(MI['blk0']); ms = len(sel)
ch = np.load(os.path.join(H, 'modeinfo_G.npz'))['charge_anti']; n = np.round(ch).astype(int)
e = np.load(os.path.join(H, 'e_opt_inv.npy')); zeta = np.zeros(m, complex); zeta[sel] = e[:ms] - 1j * e[ms:]
def hz(z, q):
    u = np.concatenate([U(Xt, q[i:i + 200]) for i in range(0, len(q), 200)]); B = np.sum(np.abs(u) ** 2, 1) + tail
    return B / (u @ z).real ** 2 - 1
rng = np.random.default_rng(3); Q = haar(rng, 3000); out = dict(rows=[])
for a in np.linspace(0, np.pi, 13)[:-1]:
    for sgn in (1, -1):
        za = zeta * np.exp(1j * sgn * n * 2 * a); hs = hz(za, Q); best = float(hs.max()); neg = bool((hs < -1).any() or not np.isfinite(hs).all())
        for c in Q[np.argsort(-hs)[:6]]:
            f = lambda t: -np.log1p(hz(za, qmul(c[None], qexp(t.reshape(1, 3, 3))))[0])
            r = minimize(f, np.zeros(9), method='BFGS', options=dict(maxiter=150)); best = max(best, float(np.expm1(-r.fun)))
        out['rows'].append(dict(a=float(a), sgn=sgn, sup_h_local=best, Fe_sign_change=neg)); print(out['rows'][-1], flush=True)
out['sup_over_circle'] = max(r['sup_h_local'] for r in out['rows']); out['res'] = res('circ')
json.dump(out, open(os.path.join(H, 'circ_check.json'), 'w'), indent=1); print(json.dumps({k: out[k] for k in ['sup_over_circle', 'res']}))
