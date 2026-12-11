"""A18 joint (psi-uniform) multiplier search by ADMM on the moment side (NUMERIC search; certificate checked by verify18.py).
Primal (certificate):  max t  s.t.  F_j := P_V G_c(psi_j) + sum_r f_r(psi_j) L_r  >= t I  (j = 1..J),  L_r in V_perp  (real, Z2xZ2-invariant).
  D = 0: one constant multiplier L (this is what S-fixed transport of a single-point dual uses, with L = P_perp S(0), NOT optimised jointly).
Moment side: min sum_j <P_V G_j, X_j>  s.t. X_j >= 0,  P_perp(sum_j f_r(psi_j) X_j) = 0 (all r),  sum_j tr X_j = n J.
ADMM (as k3admm / psi_admm2): X = Pi_A(Y - U - C/rho); Y = Pi_PSD(alpha X + (1-alpha) Y + U); U += alpha X + (1-alpha)Y - Y_new.
Certificate estimate: S_j = -rho U_j, L_r = least-squares fit over j of P_perp S_j in the basis f_r (one P_V per r); est = min_j lambda_min(F_j).
Usage: admm18.py name c D psi_lo psi_hi J cpu_budget [warm(npz|none)] [every]
Saves data18/<name>.npz (best dual: L_r blocks + Y,U) and <name>.json (log)."""
import numpy as np, sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
name, c, D, plo, phi, J, budget = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7])
warm = sys.argv[8] if len(sys.argv) > 8 else 'none'; EVERY = int(sys.argv[9]) if len(sys.argv) > 9 else 10
dat = Data(c); nbs = dat.nbs; res('load')
psis = np.linspace(plo, phi, J) if J > 1 else np.array([plo]); pc = 0.5 * (plo + phi)
fs, dfs = fbasis(D, pc); R = len(fs); M = np.array([[f(p) for f in fs] for p in psis])     # J x R
Mplus = np.linalg.pinv(M); Gproj = M @ Mplus                                            # projector onto range(M) (J x J)
Ginv_MT = np.linalg.pinv(M.T @ M) @ M.T                                                 # R x J
ALPHA = 1.6
if warm != 'none':
    w = np.load(warm); rho = float(w['rho']) if 'rho' in w.files else 1e-3
    jm = (lambda j: int(np.argmin(np.abs(np.asarray(w['psis']) - psis[j])))) if 'psis' in w.files else (lambda j: j)   # nearest-psi warm map (A18 retry, J may differ)
    if 'Y0_0' in w.files: Ys = [[w[f'Y{jm(j)}_{b}'].copy() for b in range(4)] for j in range(J)]; Us = [[w[f'U{jm(j)}_{b}'].copy() for b in range(4)] for j in range(J)]
    else: Ys = [[w[f'Y{b}'].copy() for b in range(4)] for _ in range(J)]; Us = [[w[f'U{b}'].copy() for b in range(4)] for _ in range(J)]
    del w
else:
    rho = 1e-3; Ys = [[np.eye(nb) for nb in nbs] for _ in range(J)]; Us = [[np.zeros((nb, nb)) for nb in nbs] for _ in range(J)]
Cs = [dat.Gc(p) for p in psis] if J <= 6 else None                                     # cache C_j only when cheap in memory
def C(j): return Cs[j] if Cs is not None else dat.Gc(psis[j])
res('init')
def estimate():
    Ls = []
    for r in range(R):
        Sr = [np.zeros((nb, nb)) for nb in nbs]
        for j in range(J):
            for b in range(4): Sr[b] += (-rho * Mplus[r, j]) * Us[j][b]
        Ls.append(dat.Pperp([0.5 * (B + B.T) for B in Sr])); del Sr
    lms = []
    for j in range(J):
        Cj = C(j); F = [Cj[b] + sum(M[j, r] * Ls[r][b] for r in range(R)) for b in range(4)]; lms.append(lmin_blocks(F)[0]); del F
    return min(lms), lms, Ls
t0 = time.process_time(); it = 0; log = []
best, lms, Ls = estimate(); bit = 0; print('warm est', best, [f'{x:.3e}' for x in lms], flush=True)
def save(Ls, extra):
    sv = {f'L{r}_{b}': Ls[r][b] for r in range(R) for b in range(4)}
    np.savez(os.path.join(DATA, name + '.tmp.npz'), rho=rho, D=D, pc=pc, psis=psis, c=c, **sv, **{f'Y{j}_{b}': Ys[j][b] for j in range(J) for b in range(4)}, **{f'U{j}_{b}': Us[j][b] for j in range(J) for b in range(4)})
    os.replace(os.path.join(DATA, name + '.tmp.npz'), os.path.join(DATA, name + '.npz'))
save(Ls, {}); del Ls
while time.process_time() - t0 < budget:
    # pass 1: Z_j = Y_j - U_j - C_j / rho; Ssum_r = sum_j M_jr Z_j; traces
    Ssum = [[np.zeros((nb, nb)) for nb in nbs] for _ in range(R)]; trZ = np.zeros(J)
    for j in range(J):
        Cj = C(j)
        for b in range(4):
            Zb = Ys[j][b] - Us[j][b] - Cj[b] / rho; trZ[j] += np.trace(Zb)
            for r in range(R): Ssum[r][b] += M[j, r] * Zb
    # Lambda = (M^T M)^{-1} P_perp(Ssum): X_j = Z_j - sum_r M_jr Lambda_r keeps P_perp(sum_j f_r X_j) = 0
    Pp = [dat.Pperp(S) for S in Ssum]; del Ssum
    GinvMTM = np.linalg.pinv(M.T @ M)
    Lam = [[sum(GinvMTM[r, s] * Pp[s][b] for s in range(R)) for b in range(4)] for r in range(R)]; del Pp
    trL = np.array([sum(np.trace(Lam[r][b]) for b in range(4)) for r in range(R)])
    trX = trZ - M @ trL; tau = (n * J - trX.sum()) / (n * J)
    rp = 0.0; rd = 0.0; obj = 0.0
    for j in range(J):
        Cj = C(j)
        for b in range(4):
            Xb = Ys[j][b] - Us[j][b] - Cj[b] / rho - sum(M[j, r] * Lam[r][b] for r in range(R)); Xb[np.diag_indices(nbs[b])] += tau
            Xh = ALPHA * Xb + (1 - ALPHA) * Ys[j][b]; rp += float(np.linalg.norm(Xb - Ys[j][b])) ** 2; del Xb
            Wb = Xh + Us[j][b]; del Xh; Wb = 0.5 * (Wb + Wb.T); ev, Qv = np.linalg.eigh(Wb)
            Yn = (Qv * np.maximum(ev, 0)) @ Qv.T; del Qv
            rd += float(rho * np.linalg.norm(Yn - Ys[j][b])) ** 2; Us[j][b] = Wb - Yn; Ys[j][b] = Yn; obj += float(np.sum(Cj[b] * Yn)); del Wb
    del Lam; it += 1
    if it % 5 == 0:
        info = dict(it=it, rp=rp ** 0.5, rd=rd ** 0.5, obj_mu=obj / (n * J), cpu=time.process_time() - t0); log.append(info); print(info, flush=True)
    if it % EVERY == 0:
        e, lms, Ls = estimate(); print('it', it, 'est', f'{e:.4e}', 'best', f'{best:.4e}', 'per-psi', [f'{x:.2e}' for x in lms], flush=True)
        if e > best: best = e; bit = it; save(Ls, {})
        del Ls
        json.dump(dict(name=name, c=c, D=D, psis=list(psis), J=J, it=it, best_est=best, best_it=bit, rho=rho, log=log), open(os.path.join(HERE, name + '.json'), 'w'), indent=1)
json.dump(dict(name=name, c=c, D=D, psis=list(psis), J=J, it=it, best_est=best, best_it=bit, rho=rho, log=log), open(os.path.join(HERE, name + '.json'), 'w'), indent=1)
print('done best est', best, 'at it', bit, flush=True); res('end')
