"""A12 item 4 (opt_e3 = opt_e2 with the FULLY G-invariant modes: Perron block AND anti-diagonal charge 0, modeinfo_G.npz inv0, 8 modes), so that
the reduction lemma (8.2) applies to h_e.  Original docstring: A12 item 1a: optimal e restricted to the U(1)-invariant (charge-0, Perron block) modes; real form w' with phi^T w' = Fe;
writes k3 tag dirs exe<c> with X' = [sqrt((1+c)/c) w', X] and sig = [+1, -1...] so that k3admm's G_c = (1+c) w'w'^H - sum_k x_k x_k^H - tail/n I.
NUMERIC (the e search); the later ADMM verify is the rigorous* step."""
import numpy as np, sys, os, json, shutil
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from common11 import *
from scipy.optimize import nnls, minimize
Xt, tail = load('ex9149'); m = Xt.shape[-1]; MI = np.load(os.path.join(H, 'modeinfo.npz')); sel = np.flatnonzero(np.load(os.path.join(H, 'modeinfo_G.npz'))['inv0']); ms = len(sel)
rng = np.random.default_rng(4)
def feats_all(q):
    u = np.concatenate([U(Xt, q[i:i + 200]) for i in range(0, len(q), 200)]); B = np.sum(np.abs(u) ** 2, 1) + tail
    us = u[:, sel]; return np.concatenate([us.real, us.imag], 1) / np.sqrt(B)[:, None]
def he(e, q): f = feats_all(q); return 1 / (f @ e) ** 2 - 1
Q = np.concatenate([haar(rng, 4000), np.load(os.path.join(H, '..', 'a11', 'results_qstar_ex9149.npy'))]) if os.path.exists(os.path.join(H, '..', 'a11', 'results_qstar_ex9149.npy')) else haar(rng, 4000)
def minnorm(F):
    Mb = 1e3; A = np.vstack([F.T, Mb * np.ones(len(F))]); b = np.zeros(F.shape[1] + 1); b[-1] = Mb
    lam, _ = nnls(A, b, maxiter=50 * len(F)); w = F.T @ lam; return w / np.linalg.norm(w), np.linalg.norm(w)
def localmax(e, q0):
    out = []
    for c in q0:
        f = lambda t: -np.log1p(he(e, qmul(c[None], qexp(t.reshape(1, 3, 3))))[0])
        r = minimize(f, np.zeros(9), method='BFGS', options=dict(maxiter=200)); out.append((np.expm1(-r.fun), qmul(c[None], qexp(r.x.reshape(1, 3, 3)))[0]))
    return out
hist = []
for rnd in range(6):
    e, t = minnorm(feats_all(Q)); hs = he(e, Q); lm = localmax(e, Q[np.argsort(-hs)[:12]]); hl = max(b[0] for b in lm)
    hist.append(dict(round=rnd, sup_h_samples=float(1 / t ** 2 - 1), sup_h_localmax=float(hl))); print(hist[-1], flush=True)
    Q = np.concatenate([Q, np.array([b[1] for b in lm]), haar(rng, 500)])
fresh = haar(np.random.default_rng(99), 20000); hf = he(e, fresh)
# real form
zeta = np.zeros(m, complex); zeta[sel] = e[:ms] - 1j * e[ms:]
X = Xt.reshape(-1, m); w = X @ zeta
qs = haar(np.random.default_rng(7), 60)[:, 0]; Pm = FP.phis(qs); P = np.linalg.lstsq(Pm, Pm.conj(), rcond=None)[0].T     # conj(phi) = P phi
assert np.abs(Pm.conj() - Pm @ P.T).max() < 1e-12
P3 = np.einsum('ai,bj,ck->abcijk', P, P, P).reshape(2744, 2744)
wr = 0.5 * (w + P3.T @ w.conj())
tq = haar(np.random.default_rng(8), 300); vals = np.einsum('na,nb,nc,abc->n', FP.phis(tq[:, 0]), FP.phis(tq[:, 1]), FP.phis(tq[:, 2]), wr.reshape(14, 14, 14))
uu = U(Xt, tq); Fe = (uu @ zeta).real
out = dict(n_sel=int(ms), rounds=hist, sup_h_e_opt_G=float(hl), fresh20000_max=float(hf.max()), Fe_min_fresh=float(((feats_all(fresh)) @ e).min()),
           real_form_err=float(np.abs(vals - Fe).max()), imag_max=float(np.abs(vals.imag).max()))
np.save(os.path.join(H, 'e_opt_G.npy'), e); np.save(os.path.join(H, 'w_real_G.npy'), wr)
K3 = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3'
Z = np.load(os.path.join(K3, 'ex9149', 'X.npz'))
for c in [float(np.ceil(100 * hl + 1.5) / 100)]:
    tg = 'exg%d' % round(100 * c); out['tag'] = tg; dd = os.path.join(K3, tg); os.makedirs(dd, exist_ok=True)
    Xn = np.concatenate([np.sqrt((1 + c) / c) * wr[:, None], X], 1); sig = np.concatenate([[1.0], -np.ones(m)])
    np.savez(os.path.join(dd, 'X.npz'), X=Xn, sig=sig, tail=Z['tail'], th=Z['th'], S0=Z['S0'])
    for f in ['Vm.npz', 'Gm.npz']:
        if not os.path.exists(os.path.join(dd, f)): os.symlink(os.path.join(K3, 'ex9149', f), os.path.join(dd, f))
    L = np.load(os.path.join(K3, 'ex9149', 'lin.npz')); np.savez(os.path.join(dd, 'lin.npz'), cones=L['cones'], c=c, n=L['n'], obj=np.zeros(1), trace=np.zeros(1))
out['res'] = res('opt_e3'); print(json.dumps(out, indent=1)); json.dump(out, open(os.path.join(H, 'opt_e3.json'), 'w'), indent=1)
