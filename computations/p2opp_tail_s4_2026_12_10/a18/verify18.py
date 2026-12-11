"""A18 rigorous* (float64, Weyl allowances, no directed rounding) continuous-psi check of a joint multiplier from admm18.py:
F(psi) = P_V G_c(psi) + sum_r f_r(psi) L_r is a fixed trig polynomial (degree <= 4) in psi.  Since F(psi) - G_c(psi) = sum_r f_r(psi) L_r
lies in V_perp up to the residual rv (P_V L_r computed), for every x with link 0 at q(psi):  g_c(psi, x) = Phi^* F(psi) Phi - Phi^* P_V(L(psi)) Phi
>= (lambda_min F(psi) - eig_err - rv) |Phi|^2.  lambda_min is 1-Lipschitz in operator norm (Weyl), and
||F'(psi)|| <= Lam := sum_{m=1..4} m (||P_V A_m||_op + ||P_V C_m||_op) + sum_r sup|f_r'| ||L_r||_op.
Adaptive cover of [psi_lo, psi_hi]: certified radius around psi_k is (lambda_k - eig_err - rv)/Lam (as psi_cover.py).
Usage: verify18.py name psi_lo psi_hi [c_override]"""
import numpy as np, sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
name, plo, phi = sys.argv[1], float(sys.argv[2]), float(sys.argv[3])
w = np.load(os.path.join(DATA, name + '.npz')); c = float(w['c']); D = int(w['D']); pc = float(w['pc'])
fs, dfs = fbasis(D, pc); R = len(fs); Ls = [[w[f'L{r}_{b}'] for b in range(4)] for r in range(R)]; del w
dat = Data(c); res('load')
def opn(Bl): return max(float(np.abs(np.linalg.eigvalsh(0.5 * (B + B.T))).max()) for B in Bl)
LamG = sum(m * (opn(dat.PG[m]) + opn(dat.PG[4 + m])) for m in range(1, 5))
grid = np.linspace(plo, phi, 2001)
LamL = sum(float(np.abs(dfs[r](grid)).max()) * 1.0001 * opn(Ls[r]) for r in range(R))
rv = 0.0
for r in range(R):
    P = dat.PV(Ls[r]); rv += float(np.abs(fs[r](grid)).max()) * 1.0001 * float(np.sqrt(sum(np.linalg.norm(B) ** 2 for B in P))); del P
Lam = LamG + LamL; print('LamG', LamG, 'LamL', LamL, 'rv', rv, flush=True)
def F(p):
    out = dat.Gc(p)
    for r in range(R):
        fr = float(fs[r](p))
        for b in range(4): out[b] += fr * Ls[r][b]
    return out
pts = []; ps = plo; covered = plo; ok = True; t0 = time.process_time()
lm, er = lmin_blocks(F(ps)); r0 = (lm - er - rv) / Lam
pts.append(dict(psi=ps, lmin=lm, eig_err=er, radius=r0)); print(pts[-1], flush=True)
if r0 <= 0: ok = False
else: covered = ps + r0; ps = ps + 1.9 * r0
while ok and covered < phi:
    ps = min(ps, phi); lm, er = lmin_blocks(F(ps)); r = (lm - er - rv) / Lam
    pts.append(dict(psi=ps, lmin=lm, eig_err=er, radius=r))
    if len(pts) % 20 == 0: print(pts[-1], 'covered', covered, flush=True)
    if r <= 0 or ps - r > covered: ok = False; print('FAIL at', pts[-1], flush=True); break
    covered = ps + r; ps = ps + 1.9 * r
covered = min(covered, phi) if ok or covered < phi else covered
out = dict(name=name, c=c, D=D, pc=pc, Lam=Lam, LamG=LamG, LamL=LamL, rv=rv, n_eval=len(pts), cpu_s=time.process_time() - t0,
           certified_interval=[plo, float(min(covered, phi))], complete=bool(ok and covered >= phi), lmin_min=min(p['lmin'] for p in pts), pts=pts)
json.dump(out, open(os.path.join(HERE, f'verify_{name}.json'), 'w'), indent=1)
print('CERTIFIED psi in [%.6f, %.6f]' % (plo, min(covered, phi)), 'complete', out['complete'], 'evals', len(pts), flush=True); res('end')
