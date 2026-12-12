"""A70 Goal 1: the t0<->t1 swap W_X at the G' level (K-real, n = 2744), numeric verification (float).
Single-link X: (s,a,b) -> (s,b,a) with sign (-1)^(a+b) (found by a70_symX_diag.py over the 8 A56 sign patterns x linear/antilinear; the A56 T_ex-level
check used trivial signs -- the G'-level map needs (-1)^(a+b) per rest link, i.e. a diagonal +-1 gauge, linear, same psi).  Rest-link (3 links) permutation Pi3 = p (x) p (x) p
on n = 14^3; P_V = (x)_links Pi1 on entry pairs (common18.PVfull), so P_V commutes with M -> Pi3 M Pi3^T iff Pi1 commutes with p (x) p on the 196 pair space.
K-real form U_X = U^* Pi3 U, U = Q diag(1_{n+}, i 1_{n-}); real orthogonal iff the (+,-) blocks of Q^T Pi3 Q vanish.
Tests: (i) U_X^T U_X = I; (ii) [Pi1, p(x)p] = 0 and P_V(U_X L U_X^T) for L in V-perp; (iii) U_X C_k(src) U_X^T = C_k(tgt) for all 9 psi-Fourier coefficients
(=> G'(tgt, psi) = U_X G'(src, psi) U_X^T for ALL psi) on m = (pi/4+0.02, pi/4) -> m' = (pi/4, pi/4+0.02) (fresh A70 build), p2 = (pi/2, pi/4) -> p11 = (pi/4, pi/2)
(fresh A70 build from A56 texb), p1 -> p1; (iv) writes the conjugated m witnesses U_X L_m U_X^T for the m' fiber.  -> a70_symX_G.json.  numeric (float), U(1)-false."""
import numpy as np, sys, os, json, time, resource
os.environ.setdefault('DATA25', '/tmp/ym35/a55/kp1'); os.environ.setdefault('BTAG', 'a55p1')
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common25 as C25
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
n = C25.n; npl = C25.npl; Q = C25.Q; d = 14; t00 = time.time(); out = dict(tag='U(1)-false', label='numeric (float)')
idx = [tuple(int(x) for x in t) for t in BL.idx]; pos = {t: i for i, t in enumerate(idx)}; p = np.array([pos[(s, b, a)] for s, a, b in idx])
I3 = np.array(np.unravel_index(np.arange(n), (d,) * 3)); P3 = np.ravel_multi_index(p[I3], (d,) * 3)       # (Pi3 v)[P3[i]] = E[i] v[i]
e1 = np.array([(-1.0) ** (a + b) for (s, a, b) in idx]); E = np.prod(e1[I3], axis=0)
Ppp = (p[:, None] * d + p[None, :]).ravel(); Pi1 = C25.Pi1
out['Pi1_commute_maxabs'] = float(np.abs(Pi1[np.ix_(Ppp, Ppp)] - Pi1).max()); Epp = (np.array([(-1.0) ** (a + b) for (s, a, b) in idx])[:, None] * np.array([(-1.0) ** (a + b) for (s, a, b) in idx])[None, :]).ravel()
out['Pi1_commute_signed_maxabs'] = float(np.abs(Epp[:, None] * Pi1[np.ix_(Ppp, Ppp)] * Epp[None, :] - Pi1).max())
# K-real U_X = Q^T Pi3 Q
PQ = np.empty_like(Q); PQ[P3] = E[:, None] * Q; UQ = Q.T @ PQ; del PQ
out['UX_offdiag_pm_fro'] = float(np.hypot(np.linalg.norm(UQ[:npl, npl:]), np.linalg.norm(UQ[npl:, :npl])))
UX = UQ.copy(); UX[:npl, npl:] = 0; UX[npl:, :npl] = 0; del UQ
out['UX_orth_maxabs'] = float(np.abs(UX.T @ UX - np.eye(n)).max())
out['UX_nnz_per_row_max'] = int((np.abs(UX) > 1e-12).sum(1).max()); out['UX_is_involution_maxabs'] = float(np.abs(UX @ UX - np.eye(n)).max())
UX.tofile('/tmp/ym35/a70/UX.bin'); print('UX', json.dumps(out), flush=True)
conj = lambda M: UX @ M @ UX.T
def ld(path): return np.fromfile(path, dtype=np.float64).reshape(n, n)
# P_V commutation on a random K-real symmetric matrix projected to V-perp, and on random matrices
rng = np.random.default_rng(7); M = rng.standard_normal((n, n)); M = 0.5 * (M + M.T)
Mr, Mi = C25.rotor_parts(M); A = C25.dd.PVfull(Mr); B = C25.dd.PVfull(Mi); Gk, lk = C25.kreal(A, B); del Mr, Mi, A, B
Lp = M - Gk; del Gk                     # Lp = (1 - P_V) M in V-perp (K-real)
out['PV_randperp_fro'] = C25.PV_fro(Lp); out['PV_conj_randperp_fro'] = C25.PV_fro(conj(Lp)); out['randperp_fro'] = float(np.linalg.norm(Lp)); del Lp
Mr, Mi = C25.rotor_parts(M); A = C25.dd.PVfull(Mr); B = C25.dd.PVfull(Mi); G1, _ = C25.kreal(A, B); del Mr, Mi, A, B
Mc = conj(M); Mr, Mi = C25.rotor_parts(Mc); A = C25.dd.PVfull(Mr); B = C25.dd.PVfull(Mi); G2, _ = C25.kreal(A, B); del Mr, Mi, A, B, Mc
out['PV_commute_rand_maxabs'] = float(np.abs(conj(G1) - G2).max()); out['PV_rand_scale'] = float(np.abs(G1).max()); del G1, G2, M
print('PV', {k: out[k] for k in out if k.startswith('PV')}, flush=True)
pairs = [('m->mp', '/tmp/ym35/a67/k_m0.04', '/tmp/ym35/a70/k_mp'), ('p2->p11', '/tmp/ym35/a55/kp2', '/tmp/ym35/a70/k_p11'), ('p1->p1', '/tmp/ym35/a55/kp1', '/tmp/ym35/a55/kp1'),
         ('dm->dm', '/tmp/ym35/a68/k_dm', '/tmp/ym35/a68/k_dm')]
out['pairs'] = {}
for nm, sd, td in pairs:
    if not os.path.exists(td + '/C8.bin'): out['pairs'][nm] = 'missing'; continue
    rows = []; worst = 0.0; worst_rel = 0.0; alt = 0.0
    for k in range(9):
        Cs = ld(f'{sd}/C{k}.bin'); Ct = ld(f'{td}/C{k}.bin'); X = conj(Cs); dmax = float(np.abs(X - Ct).max()); sc = float(np.abs(Ct).max())
        if k >= 5: alt = max(alt, float(np.abs(X + Ct).max()) / sc)       # psi -> -psi alternative (sin terms flip)
        rows.append(dict(k=k, maxabs_diff=dmax, scale=sc, rel=dmax / sc)); worst = max(worst, dmax); worst_rel = max(worst_rel, dmax / sc); del Cs, Ct, X
    # op-norm bound of the all-psi difference: sup_psi ||D(psi)|| <= sum_k ||D_k||_F
    out['pairs'][nm] = dict(coef=rows, maxabs=worst, maxrel=worst_rel, alt_minus_psi_rel=alt)
    print(nm, worst, worst_rel, 'alt', alt, round(time.time() - t00, 1), flush=True)
# conjugated m witnesses (A68/A60/A59 7-node set) and their V-perp residuals
A, A6, S8 = '/tmp/ym35/a59', '/tmp/ym35/a60', '/tmp/ym35/a68'
FM = [(0, S8 + '/n_m_q0'), (0.0625, S8 + '/n_m_qm1'), (0.125, A6 + '/p1_1'), (0.1875, A6 + '/p1_m3'), (0.25, A + '/p1_2'), (0.375, A + '/p1_3'), (0.5, A + '/p1_4')]
wit = []
for u, dd in FM:
    L = ld(dd + '/L.bin'); X = conj(L); f = f'/tmp/ym35/a70/wmp_{u}.bin'; X.tofile(f)
    wit.append(dict(psi_over_pi=u, src=dd, out=f, PV_L_fro=C25.PV_fro(L), PV_UXLUX_fro=C25.PV_fro(X), L_fro=float(np.linalg.norm(L)))); del L, X
    print('wit', json.dumps(wit[-1]), flush=True)
out['witnesses'] = wit
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a70_symX_G.json'), 'w'), indent=1); print('DONE', flush=True)
