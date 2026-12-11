"""A34 = A33 + (i) BFULL=1: the FULL dG'/dc matrix B = B28_<TAG>.bin (G' is affine in c: build25 weight w0 = c on the Perron mode) is added,
Gpen = G'(c0) + M B = G'(c0 + M) EXACTLY, and Gpen itself is the certified target (Mcert = 0): primal_lmin = lmin(Gpen + L_k) <= f(c0 + M) <= dual_b0 = Tr(Yf Gpen),
L witnesses are saved for M != 0 as L34_<TAG>_M<M>.bin; A29-A33 used only the top eigenvector of B (rank-1 surrogate, penalty mode, certificates at c0);
(ii) STOP_P env (default 1e-6): primal early-stop threshold; (iii) RESUME_V default 33, outputs/checkpoints renamed *34*. Everything else A33 verbatim.
A33 = A32 + (i) RESUME_V default 32, outputs/checkpoints renamed *33*; (ii) B optional: if B28_<TAG>.bin is absent (M must be 0)
the solver runs without B (bvec = None, b_B / c*-lower-bound reported as None; B only ever entered the b_B diagnostic when M = 0);
(iii) Lwarm = 'zero' gives a cold start from L = 0 (Z0 = Gibbs state of the bottom 64 eigvectors of G', U0 = -(G' - lmin I)/rho).
Iteration, certificates and final from-disk re-checks are A32 verbatim.
A32 = A31 + (i) RESUME_V env (default 31): resume reads ck<RV>_/Z<RV>_/U<RV>_ checkpoints; (ii) on resume rho is clamped to
[RHOMIN, RHOMAX] immediately (U rescaled so rho U, hence the multiplier, is unchanged) -- A31 only clamped at the next it%5;
(iii) all outputs/checkpoints renamed *32*.  Everything else (iteration, certificates, final from-disk re-checks) is A31 verbatim.
A31 = A30 primal-dual ADMM + (i) full warm start from A30 witnesses (Z0 = Pi_psd(Y30)/Tr, U0 = -(Gpen + L30 - lmin I)/rho,
the A30 convention U <= 0, so that L_0 = -(I-P_V)(Gpen + rho U0) = L30 exactly when I in V; checked at it=0), (ii) rho clamped to [RHOMIN, RHOMAX]
(U rescaled so rho U is unchanged), (iii) (Z, U, rho) checkpoints Z31_/U31_<TAG>.bin + ck31_<TAG>.json every check, resume with RESUME=1,
(iv) early stop on primal_lmin > +1e-6 or dual_b0 < -1e-6 (checked every EVERY iterations).
Original A30 docstring follows.
A30 primal-dual ADMM (K-real basis; DATA25/BTAG as common25).  usage: admm30.py Lwarm psi M budget_s TAG [Zwarm]
Problem (dual):  min Tr(Y Gpen) s.t. Y in V (P_V Y = Y), Tr Y = 1, Z >= 0, Y = Z;  Gpen = G'(c0) + M B (default M = 0).
Scaled ADMM with over-relaxation alpha:  Y = Pi_aff(Z - U - Gpen/rho);  Yh = alpha Y + (1-alpha) Z;  Z = Pi_psd(Yh + U);  U += Yh - Z.
Sign convention (checked in sanity30.py): U = W - Pi_psd(W) <= 0 after every Z-step; Lagrange multiplier of Y = Z is Lam = rho U <= 0.
Primal multiplier:  L_k = -(I - P_V)(Gpen + rho U_k) in V_perp,  so  G' + L_k = P_V(G' + rho U_k) - rho U_k  (M = 0);
weak duality for every L in V_perp and every feasible Y:  lmin(G' + L) <= Tr(Y (G'+L)) = Tr(Y G')  (Tr(Y L) = 0).
Hence  primal_lmin = lmin(G' + L_k) <= f(c0) <= dual_b0 = Tr(Yf G'),  Yf = (Y + delta I)/Tr (rigorous* float)."""
import numpy as np, sys, os, json, resource, time
import scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
Lfile, psi, Mpen, budget, TAG = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
Zwarm = sys.argv[6] if len(sys.argv) > 6 else ''
from common25 import *
ALPHA = float(os.environ.get('ALPHA', '1.7')); RHOF = float(os.environ.get('RHOF', '0.3')); EVERY = int(os.environ.get('EVERY', '10'))
c0 = float(BINFO['c']); t00 = time.time()
RHOMIN = float(os.environ.get('RHOMIN', '5e-4')); RHOMAX = float(os.environ.get('RHOMAX', '0.04')); RESUME = os.environ.get('RESUME', '') == '1'
out = dict(rhomin=RHOMIN, rhomax=RHOMAX, resume=RESUME, btag=BTAG, twist=[np.pi / 2 + BINFO['twist_offset'][0], np.pi / 2 + BINFO['twist_offset'][1]], psi=psi, M=Mpen, Lwarm=Lfile, Zwarm=Zwarm, c0=c0, alpha=ALPHA, rhof=RHOF)
_bf = os.path.join(DATA25, f'B28_{TAG}.bin'); out['B_present'] = os.path.exists(_bf)
if out['B_present']:
    Bm = np.fromfile(_bf).reshape(n, n); eb, vb = sl.eigh(Bm, subset_by_index=[n - 1, n - 1], driver='evr'); del Bm
    bvec = vb[:, 0] * np.sqrt(eb[0]); out['x0_norm2'] = float(eb[0]); del vb
else:
    assert Mpen == 0, 'M != 0 needs B28_<TAG>.bin'; bvec = None; out['x0_norm2'] = None
G = Gp(psi); trG = float(np.trace(G)); out['trG'] = trG; out['G_fro'] = float(np.linalg.norm(G))
def trB(Y): return float(bvec @ (Y @ bvec)) if bvec is not None else 0.0
BFULL = os.environ.get('BFULL', '') == '1'; out['BFULL'] = BFULL; STOP_P = float(os.environ.get('STOP_P', '1e-6')); out['stop_p'] = STOP_P
if BFULL and Mpen != 0:
    Bm = np.fromfile(_bf).reshape(n, n); out['B_asym'] = float(np.abs(Bm - Bm.T).max()); G += Mpen * 0.5 * (Bm + Bm.T); del Bm
    Mcert = 0.0; out['c_target'] = c0 + Mpen     # G = G'(c0 + M) exactly; certificates for f(c0 + M)
else:
    if Mpen != 0: G += Mpen * np.outer(bvec, bvec)          # G now = Gpen;  Tr(Y G') = Tr(Y Gpen) - M bB
    Mcert = Mpen; out['c_target'] = c0
out['Gpen_fro'] = float(np.linalg.norm(G))
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def proj_aff(X):
    P = PVk(X); P[np.diag_indices(n)] += (1.0 - np.trace(P)) / n; return P
if Lfile == 'zero': S = G.copy()
else: L = np.fromfile(os.path.join(DATA25, Lfile), dtype=np.float64).reshape(n, n); S = G + L; del L
ev, V = sl.eigh(S, subset_by_index=[0, 63], driver='evr', check_finite=False); lam0 = float(ev[0]); out['warm_lmin_GpenL'] = lam0
S[np.diag_indices(n)] -= lam0          # S = Gpen + L - lam0 I >= 0
if Zwarm:
    Z = np.fromfile(os.path.join(DATA25, Zwarm)).reshape(n, n); del V
    e, Qv = np.linalg.eigh(0.5 * (Z + Z.T)); Z = (Qv * np.maximum(e, 0)) @ Qv.T; del Qv; Z /= np.trace(Z)
else:
    wt = np.exp(-(ev - ev[0]) / 1e-6); wt /= wt.sum(); Z = (V * wt) @ V.T; del V
rho = RHOF * out['Gpen_fro'] if 'RHO0' not in os.environ else float(os.environ['RHO0'])
rho = min(max(rho, RHOMIN), RHOMAX)
U = -S / rho; del S
it0 = 0
if RESUME:
    RV = os.environ.get('RESUME_V', '33'); ck = json.load(open(os.path.join(HERE, f'ck{RV}_{TAG}.json'))); rho = float(ck['rho']); it0 = int(ck['it'])
    Z = np.fromfile(os.path.join(DATA25, f'Z{RV}_{TAG}.bin')).reshape(n, n); U = np.fromfile(os.path.join(DATA25, f'U{RV}_{TAG}.bin')).reshape(n, n)
    out['resume_rho_ck'] = rho; rc = min(max(rho, RHOMIN), RHOMAX); U *= rho / rc; rho = rc; out['resume_rho_clamped'] = rho
    out['resume_from_it'] = it0
res('init'); out['rho0'] = rho; out['S_fro_over_Z_fro'] = float(np.linalg.norm(U) * rho / np.linalg.norm(Z))
log = []; checks = []; best_d = None; best_p = None
def dual_cert(Y, it):
    e0 = float(sl.eigh(Y, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
    dl = max(0.0, -e0) * (1 + 1e-9) + 1e-12; tr = float(np.trace(Y)) + n * dl
    tb = trB(Y); tg = float(np.sum(Y * G)) - Mcert * tb
    b0 = (tg + dl * trG) / tr; bB = ((tb + dl * out['x0_norm2']) / tr) if bvec is not None else None
    return dict(Y_lmin=e0, delta=dl, dual_b0=b0, b_B=bB, cstar_lb=(c0 - b0 / bB) if (b0 < 0 and bB) else None)
def primal(U, rho):
    X = G + rho * U; P = PVk(X); del X          # G' + L_k = P_V(Gpen + rho U) - rho U - M B  (L_k = -(I-P_V)(Gpen + rho U))
    P -= rho * U
    if Mcert != 0: P -= Mcert * np.outer(bvec, bvec)
    P = 0.5 * (P + P.T); lm = float(sl.eigh(P, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0]); return lm, P
def ckpt(it):
    Z.tofile(os.path.join(DATA25, f'Z34_{TAG}.bin')); U.tofile(os.path.join(DATA25, f'U34_{TAG}.bin'))
    json.dump(dict(it=it, rho=rho, btag=BTAG, psi=psi, M=Mpen), open(os.path.join(HERE, f'ck34_{TAG}.json'), 'w'))
pl0, P0 = primal(U, rho); out['init_primal_lmin'] = pl0; out['init_U_max'] = float(U.max()); del P0
print('init primal', pl0, 'warm lmin', lam0, 'Umax', out['init_U_max'], flush=True)
it = it0; stop = None
while time.time() - t00 < budget:
    W = Z - U - G / rho; Y = proj_aff(W); del W
    Yh = ALPHA * Y + (1 - ALPHA) * Z; W = Yh + U; del Yh
    e, Qv = np.linalg.eigh(W); Zn = (Qv * np.maximum(e, 0)) @ Qv.T; del Qv
    U = W - Zn; del W
    rp = float(np.linalg.norm(Y - Zn)); rd = float(rho * np.linalg.norm(Zn - Z)); Z = Zn; del Zn; it += 1
    info = dict(it=it, rp=rp, rd=rd, rho=rho, objZ=float(np.sum(Z * G)) / float(np.trace(Z)), wall=time.time() - t00); log.append(info); print(info, flush=True)
    if it % EVERY == 0 or it == 1:
        d = dual_cert(Y, it); pl, P = primal(U, rho)
        r = dict(it=it, primal_lmin=pl, **d, rp=rp, rd=rd, rho=rho, wall=time.time() - t00, cpu=time.process_time()); checks.append(r); print('check', r, flush=True)
        if best_d is None or r['dual_b0'] < best_d['dual_b0']:
            best_d = r; Y.tofile(os.path.join(DATA25, f'Y34_{TAG}_M{Mpen:g}.bin'))
        if best_p is None or pl > best_p['primal_lmin']:
            best_p = r; (P - G).tofile(os.path.join(DATA25, f'L34_{TAG}_M{Mpen:g}.bin')) if Mcert == 0 else None
        del P
        json.dump(dict(out, it=it, log=log, checks=checks, best_dual=best_d, best_primal=best_p), open(os.path.join(HERE, f'admm34_{TAG}_M{Mpen:g}.json'), 'w'), indent=1)
        ckpt(it)
        if r['dual_b0'] < -1e-6: stop = 'dual_b0<-1e-6'; break
        if pl > STOP_P: stop = f'primal_lmin>{STOP_P:g}'; break
    if it % 5 == 0:      # Boyd residual balancing (mu = 10, tau = 2); scaled U rescaled so rho U is unchanged
        if rp > 10 * rd: rho *= 2; U /= 2
        elif rd > 10 * rp: rho /= 2; U *= 2
        rc = min(max(rho, RHOMIN), RHOMAX); U *= rho / rc; rho = rc
    del Y
ckpt(it); out['stop'] = stop; out['iters'] = it
del U, Z
# final rigorous* re-checks from saved witnesses
Y = np.fromfile(os.path.join(DATA25, f'Y34_{TAG}_M{Mpen:g}.bin')).reshape(n, n); Y[np.diag_indices(n)] += best_d['delta']; Y /= np.trace(Y)
Yv = PVk(Y); out['final_Yf_PVperp_fro'] = float(np.linalg.norm(Y - Yv)); out['final_Yf_sym'] = float(np.abs(Y - Y.T).max()); del Yv
out['final_Yf_lmin'] = float(np.linalg.eigvalsh(Y)[0]); out['final_Yf_trace'] = float(np.trace(Y))
tb = trB(Y); tg = float(np.sum(Y * G)) - Mcert * tb; out['final_dual_b0'] = tg; out['final_b_B'] = tb if bvec is not None else None; out['final_cstar_lb'] = (c0 - tg / tb) if (tg < 0 and bvec is not None) else None; del Y
if Mcert == 0:
    L = np.fromfile(os.path.join(DATA25, f'L34_{TAG}_M{Mpen:g}.bin')).reshape(n, n)
    out['final_L_PV_fro'] = PV_fro(L); out['final_L_sym'] = float(np.abs(L - L.T).max())
    S = G + L; del L; out['final_primal_lmin'] = float(np.linalg.eigvalsh(S)[0]); del S
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(dict(out, log=log, checks=checks, best_dual=best_d, best_primal=best_p), open(os.path.join(HERE, f'admm34_{TAG}_M{Mpen:g}.json'), 'w'), indent=1)
print(json.dumps(out)); res('end')
