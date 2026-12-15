"""A151 (a151_lmi_poly.py): the A117 layer-corner LMIs re-certified DIRECTLY on G'_poly (no spectral cut), so that m, Lambda (A116/A117) and delta_L (A128)
become rigorous together.  U(1)-false.  Plan: a151_deltaL_plan.md (route 1).
Statement (per layer L, corner c in the A117 corner set C_L, 6 corners, 30 in all):
  Z_c := A_c - Lam' I + (Lam' - m') P_L  >= 0,   A_c = Gt_poly(c) + (L_c + L_c^T)/2,  P_L = E_r E_r^T (E_r = first r columns of the layer basis E_L),
  m' = m - delta_L - ETA, Lam' = Lam - delta_L - ETA (m, Lam = A117 best, delta_L = A128; m', Lam' are the binary64 numbers so defined, taken exactly).
  Then in E_L coordinates E^T A_c E >= diag(m'' I_r, Lam'' I) with m'' = m' - kappa, Lam'' = Lam' - kappa, kappa = Lam' dE + (Lam' - m')(2 dE + dE^2), dE >= ||E^T E - I|| (A150).
Exact objects: G'_poly(t, psi) = Kreal[Q^T PV(S(psi) F(t) S(psi)^* - tau/n I) Q] (a122/a125 node), F_b = -T_b^7/s0 (b != Perron), F_00 = (c+1) P0 - T_00^7/s0, P0 the Riesz projector of
  the top eigenvalue lam0 of T_00, s0 = lam0^7, T_b(t) the 85-term Fourier sum of the stored coefficients at the EXACT corner t, S(psi) from the stored kh and the exact Peter-Weyl
  features at the exact psi; Gt = M_tr G M_tr^T with the binary64 transport kop(u_left(dl)) (stored-data convention, as A143-A150); stored Q, Pi1, kh, T_k, witnesses L_c, E_L exact.
Rounding / perturbation budget (each step proved; arb prec 106; IEEE binary64 model of a147_vf, cdot(n) = 2 gamma_{n+2}, products: ||fl(XY) - XY||_F <= cdot(k) ||X||_F ||Y||_F):
  (1) Fourier sum: a147_M_cert.build bound + weight rounding + |e^{ik.t} - e^{ik.t~}| <= |k.(t - t~)| (t~ = binary64 corner) + the anti-Hermitian part ah of the stored T_0.
  (2) T^7 by T2, T4, T6, T7 with propagated errors; ||A^7 - B^7||_F <= 7 max(||A||, ||B||)^6 ||A - B||_F; ||T~||_2 by herm_op_ub (verified Cholesky).
  (3) Perron: Rayleigh quotient rho and residual of the float eigenvector (arb, matvec bound), lambda_1(T~) <= certified lambda_max(Q~ T~ Q~) (A147 lemma), gap g >= rho - lambda_1;
      Davis-Kahan ||P(T~) - v v^H||_F <= sqrt2 res/g; Kato-Temple lam0(T~) in [rho, rho + res^2/g]; Riesz/Bauer-Fike to the exact T (||T - T~|| <= e):
      ||P(T) - P(T~)||_F <= 2e/g / (1 - 2e/g), |lam0(T) - lam0(T~)| <= e (circle |z - lam0(T~)| = g/2, ||R|| <= 2/g).
  (4) assembly: ||S||^2 <= S2 = 4.1114289 (A147, exact), feature rounding |ph~ - ph| measured against an arb evaluation of the same Peter-Weyl formula, sparse products
      and block accumulation by cdot; PV by ((p + c196 a)^3 - p^3) ||X||_F (p = ||Pi1||, a = || |Pi1| ||); Q^T X Q, M_tr G M_tr^T by two products each; ||Q||^2, ||M_tr||^2 <= 1 + ||X^T X - I||_F.
  (5) LMI: verified Cholesky lambda_min(Z~) >= lb (a147_vf.lam_min_lb), Z~ - Z_exact bounded by (1)-(4) + ||P~ - E_r E_r^T||_F + the rounding of forming Z~; pass iff lb - eps > 0.
Stages: tcorner TAG | assemble CN | lmi CN JA JB | run | combine | phtest.   Scratch /tmp/ym35/a151 (F_TAG.bin ~ 0.3 GB per t-corner, A_CN.bin 60 MB per corner)."""
import numpy as np, sys, os, json, math, time, gc, resource, subprocess
import scipy.sparse as sp, scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H)
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE)
import a147_M_cert as MC
from a147_vf import fro_ub, nb_ub, matvec, herm_sym, lam_min_lb, herm_op_ub, gamA, cdot, up, lo, U, SAFE
from flint import arb, acb, ctx
ctx.prec = 106
PI = math.pi; d = 14; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444; ETA = float(os.environ.get('ETA151', '1e-9'))
SC = '/tmp/ym35/a151'; os.makedirs(SC, exist_ok=True); t00 = time.time()
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; b0 = keys.index((0, 0))
TAGS = {'c00': (0, 0), 'c10': (1, 0), 'c01': (0, 1), 'c11': (1, 1)}
LAYERS = {'L1': (0, 1), 'L2': (1, 2), 'L3': (2, 4), 'L4': (4, 6), 'L5': (6, 8)}
LFILE = {'L1': 'a117_cell_01.json', 'L2': 'a117_cell_12.json', 'L3': 'a117_cell_24.json', 'L4': 'a117_cell_46.json', 'L5': 'a117_cell_68.json'}
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), 'MiB', flush=True)
def A_(x): return arb(x)
def src(key): return (MC.TK0, 'T_') if key == (0, 0) else (MC.TK1, f'b{key[0]}_{key[1]}_T_')
def t_of(tag):
    a, b = TAGS[tag]; tf = (3 * PI / 4 + a * PI / 64, b * PI / 64); pi = arb.pi(); te = (3 * pi / 4 + a * pi / 64, b * pi / 64); return tf, te
def corners(L):
    JA, JB = LAYERS[L]; return ['000', '100'] + [f'{t}|{j}' for t in ('01', '11') for j in (JA, JB)]
def cn_info(cn):
    if cn == '000': return 'c00', 0
    if cn == '100': return 'c10', 0
    t, j = cn.split('|'); return ('c01' if t == '01' else 'c11'), int(j)
def fsafe(cn): return cn.replace('|', '_')
# ---------------------------------------------------------------- exact Peter-Weyl features
ISO = [[1, 0, 0], [0, None, 0], [0, None, 0], [0, 0, 1]]
def ph_exact(j, cal):
    psi = arb.pi() / 2 + j * arb.pi() / 16; q = [psi.sin(), arb(0), psi.cos(), arb(0)]
    Um = [[acb(q[0], q[1]), acb(-q[2], q[3])], [acb(q[2], q[3]), acb(q[0], -q[1])]]
    T_ = lambda M: [[M[0][0], M[1][0]], [M[0][1], M[1][1]]]; C_ = lambda M: [[x.conjugate() for x in r] for r in M]; P_ = lambda M: [[M[1][1], M[1][0]], [M[0][1], M[0][0]]]
    f = {'id': lambda M: M, 'T': T_, 'C': C_, 'CT': lambda M: C_(T_(M)), 'P': P_, 'PT': lambda M: P_(T_(M)), 'PC': lambda M: C_(P_(M)), 'PCT': lambda M: P_(C_(T_(M)))}[cal]
    D1 = f(Um); s2 = arb(2).sqrt(); iso = [[arb(1) if x == 1 else (arb(0) if x == 0 else 1 / s2) for x in r] for r in ISO]
    K = [[D1[i // 2][jj // 2] * D1[i % 2][jj % 2] for jj in range(4)] for i in range(4)]
    D2 = [[sum((iso[i][p] * K[i][jj] * iso[jj][qq] for i in range(4) for jj in range(4)), acb(0)) for qq in range(3)] for p in range(3)]
    return [acb(1)] + [s2 * D1[a][b] for a in range(2) for b in range(2)] + [arb(3).sqrt() * D2[p][qq] for p in range(3) for qq in range(3)]
def ph_pair(j):
    psi = PI / 2 + j * PI / 16; phf = phis_q(np.array([math.sin(psi), 0, math.cos(psi), 0]))[0]; best = None
    for cal in ('P',):   # fastphi calibration 'P' (printed by fastphi at import), fixed for all psi
        px = ph_exact(j, cal); dv = max(up(abs(acb(complex(phf[a]).real, complex(phf[a]).imag) - px[a])) for a in range(14))
        if best is None or dv < best[1]: best = (cal, dv)
    assert best[1] < 1e-12, best
    return phf, best
def stage_phtest():
    out = {j: ph_pair(j)[1] for j in range(9)}; json.dump(out, open(f'{SC}/phtest.json', 'w'), indent=1); log('phtest', json.dumps(out))
# ---------------------------------------------------------------- per t-corner: T_b, Perron, F_b
def getT(b, tf, te):
    d_, pref = src(keys[b]); X, dl, ah, fro = MC.build(d_, pref, tf, names=('A',)); T = X['A']; del X
    dt = [abs(arb(tf[i]) - te[i]) for i in (0, 1)]
    dtc = sum((2 * abs(arb(k[0]) * dt[0] + arb(k[1]) * dt[1]) * arb(f) for k, f in fro.items() if k != (0, 0)), arb(0))
    return T, up(arb(dl['A']) + dtc + arb(ah)), dict(dl=dl['A'], dt=up(dtc), ah=ah)
def pow7(T, n1, eT):
    m = T.shape[0]; cd = cdot(m); a = arb; N1 = a(n1)
    T2 = T @ T; fT = a(fro_ub(T)); f2 = a(fro_ub(T2)); e2 = cd * fT * fT * SAFE
    T4 = T2 @ T2; f4 = a(fro_ub(T4)); e4 = e2 * (N1 ** 2 + e2) + N1 ** 2 * e2 + cd * f2 * f2 * SAFE
    T6 = T4 @ T2; del T4; f6 = a(fro_ub(T6)); e6 = e4 * (N1 ** 2 + e2) + N1 ** 4 * e2 + cd * f4 * f2 * SAFE; del T2
    T7 = T6 @ T; del T6; e7 = e6 * N1 + cd * f6 * fT * SAFE
    E7 = e7 + 7 * (N1 + a(eT)) ** 6 * a(eT)
    return T7, up(E7), fro_ub(T7)
def stage_tcorner(tag):
    fn = f'{SC}/F_{tag}.bin'; jn = f'{SC}/F_{tag}.json'
    if os.path.exists(jn): return
    tf, te = t_of(tag); out = dict(tag=tag, t=list(tf), blocks={}); f = open(fn + '.part', 'wb')
    # Perron block
    T, eT0, inf0 = getT(b0, tf, te); nn = T.shape[0]
    w, V = sl.eigh(T); lam0f, lam1f, lminf = float(w[-1]), float(w[-2]), float(w[0]); v = np.ascontiguousarray(V[:, -1]); del V, w
    nu = arb(0)
    for z in v: nu += arb(float(z.real)) ** 2 + arb(float(z.imag)) ** 2
    snu = nu.sqrt(); y, ey = matvec(T, v); vy = acb(0)
    for vi, yi in zip(v, y): vy += acb(float(vi.real), -float(vi.imag)) * acb(float(yi.real), float(yi.imag))
    aa = vy.real / nu + arb(0, up(arb(ey) / snu)); zz = arb(0)
    for vi, yi in zip(v, y):
        zr = arb(float(yi.real)) - aa * arb(float(vi.real)); zi = arb(float(yi.imag)) - aa * arb(float(vi.imag)); zz += zr * zr + zi * zi
    res = up((arb(max(up(zz), 0.0)).sqrt() + arb(ey)) / snu); del y
    mu1p = lam1f + 1e-7; alpha = lam0f - lam1f + 0.5
    C = alpha * np.outer(v, v.conj()); C -= T; C[np.diag_indices(nn)] += mu1p; C, exC = herm_sym(C)
    dC = up((2 * gamA(4) * (arb(alpha) * arb(fro_ub(v)) ** 2 + arb(fro_ub(T)) + arb(mu1p) * arb(nn).sqrt()) + arb(exC)) * SAFE)
    rc = lam_min_lb(C, 1.0, lf=1e-7); del C; lam1_hi = up(arb(mu1p) - arb(rc['lb']) + arb(dC))
    g = arb(lo(aa)) - arb(lam1_hi); assert lo(g) > 0, 'no Perron gap'; g = arb(lo(g))
    sin_t = arb(res) / g; KT = arb(res) ** 2 / g; e0 = arb(eT0); assert up(2 * e0 / g) < 0.25, 'perturbation too large for the Riesz circle'
    riesz = 2 * e0 / g / (1 - 2 * e0 / g)
    rc_ = float(aa.mid()); dlam = arb(up(arb(aa.rad()) + KT + e0)); Lb = acb(arb(rc_, 0) + arb(0, up(dlam)), arb(0, up(dlam)))
    s0f = rc_ ** 7; s0x = Lb ** 7; inv_abs = up(abs(1 / s0x)); inv_err = up(abs(1 / s0x - 1 / arb(s0f)))
    n1, _ = herm_op_ub(T); T7, E7, f7 = pow7(T, n1, eT0); del T
    cp1 = c + 1.0; F = cp1 * np.outer(v, v.conj()); F -= T7 / s0f; fF = fro_ub(F); del T7
    eP = arb(riesz) + arb(2).sqrt() * sin_t + abs(nu - 1)
    eF = (arb(c) + 1) * eP + arb(U) * arb(cp1) + (cdot(1) + 2 * arb(U)) * arb(cp1) * nu + arb(E7) * arb(inv_abs) + arb(f7) * arb(inv_err) \
         + 2 * arb(U) * arb(f7) / arb(s0f) + arb(U) * (arb(cp1) * nu + arb(f7) / arb(s0f))
    F00 = F; del F   # written at its own index b0 (block order = keys order, as read by stage_assemble)
    out['perron'] = dict(lam0f=lam0f, lam1f=lam1f, lminf=lminf, rho=[lo(aa), up(aa)], res=res, lam1_hi=lam1_hi, gap_lo=lo(g), sin_theta=up(sin_t), kato_temple=up(KT),
                         eT=eT0, T_parts=inf0, riesz=up(riesz), dlam=up(dlam), s0f=s0f, inv_abs=inv_abs, inv_err=inv_err, nu_minus_1=up(abs(nu - 1)), nT=n1, E7=E7)
    out['blocks'][str(b0)] = dict(key=list(keys[b0]), m=nn, eT=eT0, nT=n1, E7=E7, froF=fF, eF=up(eF * SAFE)); log('perron', json.dumps(out['perron']))
    for b in range(len(keys)):
        if b == b0: f.write(np.ascontiguousarray(F00).tobytes()); del F00; continue
        T, eT, inf = getT(b, tf, te); n1, _ = herm_op_ub(T); T7, E7, f7 = pow7(T, n1, eT); del T
        F = -T7 / s0f; fF = fro_ub(F); del T7
        eF = arb(E7) * arb(inv_abs) + arb(f7) * arb(inv_err) + 2 * arb(U) * arb(fF)
        f.write(np.ascontiguousarray(F).tobytes()); del F
        out['blocks'][str(b)] = dict(key=list(keys[b]), m=sizes[b], eT=eT, nT=n1, E7=E7, froF=fF, eF=up(eF * SAFE))
        if b % 20 == 0: log('block', b, json.dumps(out['blocks'][str(b)]))
    f.close(); os.replace(fn + '.part', fn)
    eFs = [x['eF'] for x in out['blocks'].values()]; out['eF_max'] = max(eFs); out['eF_fro_total'] = up(sum((arb(x) ** 2 for x in eFs), arb(0)).sqrt())
    out['froF_total'] = up(sum((arb(x['froF']) ** 2 for x in out['blocks'].values()), arb(0)).sqrt()); out['froF_sum'] = up(sum((arb(x['froF']) for x in out['blocks'].values()), arb(0)))
    json.dump(out, open(jn, 'w'), indent=1); log('tcorner', tag, json.dumps({k: out[k] for k in ('eF_max', 'eF_fro_total', 'froF_total')}))
# ---------------------------------------------------------------- assemble A_c
def orth_dev(X):
    m = X.shape[0]; fx = fro_ub(X); G = X.T @ X; G[np.diag_indices(G.shape[0])] -= 1.0
    dev = up(arb(fro_ub(G)) + (cdot(m) * arb(fx) ** 2 + 2 * arb(U) * (arb(fx) ** 2 + arb(G.shape[0]).sqrt())) * SAFE); del G
    return up(1 + arb(dev)), dev
def two_sided(Lm, X, Rm, aL, aR, nL, nR):
    """fl(fl(Lm X) Rm) and a bound on its distance to Lm X Rm (Frobenius); aL, aR >= || |Lm| ||, || |Rm| ||; nL, nR >= ||Lm||, ||Rm||."""
    Y = Lm @ X; fX = arb(fro_ub(X)); e1 = cdot(Lm.shape[1]) * arb(aL) * fX * SAFE; Z = Y @ Rm; fY = arb(fro_ub(Y)); del Y
    e2 = cdot(Rm.shape[0]) * fY * arb(aR) * SAFE + e1 * arb(nR); return Z, up(e1 * 0 + e2)
def stage_assemble(cn):
    jn = f'{SC}/A_{fsafe(cn)}.json'
    if os.path.exists(jn): return
    tag, j = cn_info(cn); FJ = json.load(open(f'{SC}/F_{tag}.json')); S2 = arb(json.load(open('/tmp/ym35/a147/s2.json'))['S2_sup_ub'])
    phf, (cal, dph) = ph_pair(j); S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); rem = [a for a in range(4) if a != S0i]
    off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]).astype(np.int64); M = np.zeros((n, n), complex); KH2 = arb(0); nzmax = 1; Rb = arb(0); Cb = arb(0); phmax = float(np.abs(phf).max())
    for b, key in enumerate(keys):
        m = sizes[b]; F = np.fromfile(f'{SC}/F_{tag}.bin', dtype=np.complex128, count=m * m, offset=int(off[b]) * 16).reshape(m, m)
        I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I] * phf[ix[S0i]]
        KH2 += arb(float(np.sum(np.abs(KM.kh[I]) ** 2))) * (1 + arb(m) * arb(U))
        u_, inv = np.unique(row, return_inverse=True); Sr = sp.csr_matrix((y, (inv, np.arange(len(I)))), shape=(len(u_), len(I)))
        nz = int(np.bincount(inv).max()); nzmax = max(nzmax, nz)
        W = Sr @ F; del F; Mr = (Sr @ (W.conj().T)).conj().T; del W
        M[np.ix_(u_, u_)] += Mr; del Mr
        fb = arb(FJ['blocks'][str(b)]['froF']); Cb += fb; Rb += (2 * cdot(nz) + cdot(nz) ** 2) * fb
    dS = (arb(KH2) * (1 + 4 * arb(U))).sqrt() * (arb(dph) + cdot(1) * arb(phmax)) * SAFE      # ||S~ - S||_F
    S2t = (S2.sqrt() + dS) ** 2
    rM = S2t * (Rb + cdot(len(keys)) * Cb * (1 + 3 * cdot(nzmax)))                            # rounding of the assembly
    pM = S2 * arb(FJ['eF_fro_total']) + dS * (S2.sqrt() + S2t.sqrt()) * arb(FJ['froF_total'])  # exact-input propagation
    M[np.diag_indices(n)] -= tau / n; rtau = arb(U) * (arb(fro_ub(M)) + arb(tau) / arb(n).sqrt())
    eM = up((rM + pM + rtau) * SAFE)
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = np.array(Z['Pi1']); npl = Z['Q0'].shape[1] + Z['Q1'].shape[1]; del Z
    sys.path.insert(0, HERE); from common18 import Data
    class _D(Data):
        def __init__(self): self.Pi1 = Pi1
    dd = _D(); pP, _ = herm_op_ub(Pi1.astype(float)); aP = nb_ub(Pi1)[2]; q2, _ = orth_dev(Q); qn = arb(q2).sqrt(); aQ = nb_ub(Q)[2]
    pvfac = (arb(pP) + cdot(196) * arb(aP) * SAFE) ** 3 - arb(pP) ** 3
    parts = {}
    for nm, X in (('A', M.real), ('B', M.imag)):
        Xc = np.ascontiguousarray(X); fX = arb(fro_ub(Xc)); Pv = dd.PVfull(Xc); del Xc
        ePV = pvfac * fX; Y, eQ = two_sided(Q.T, Pv, Q, aQ, aQ, qn, qn); fPv = fro_ub(Pv); del Pv
        parts[nm] = (Y, up(arb(eQ) + qn * qn * ePV + qn * qn * arb(pP) ** 3 * arb(eM)))
    del M; A, eA = parts['A']; B, eB = parts['B']; del parts
    G = np.empty((n, n)); G[:npl, :npl] = A[:npl, :npl]; G[npl:, npl:] = A[npl:, npl:]; G[:npl, npl:] = -B[:npl, npl:]; G[npl:, :npl] = B[npl:, :npl]; del A, B; gc.collect()
    G = 0.5 * (G + G.T); eG = arb(eA) + arb(eB) + arb(U) * arb(fro_ub(G)); info = dict(cn=cn, tag=tag, j=j, cal=cal, dph=dph, nzmax=nzmax, dS=up(dS), eM=eM, eA=eA, eB=eB, qn2=q2, pP=pP, aP=aP, aQ=aQ)
    if cn == '000' and os.path.exists('/tmp/ym35/a118/D_00.bin'):
        ref = np.fromfile('/tmp/ym35/a110/G_00.bin').reshape(n, n) + np.fromfile('/tmp/ym35/a118/D_00.bin').reshape(n, n); ref = 0.5 * (ref + ref.T)
        info['selftest_vs_a110_G00_plus_a118_D00'] = dict(maxabs=float(np.abs(G - ref).max()), fro=float(np.linalg.norm(G - ref))); del ref
    if j != 0:
        import a114_lib as L4
        Mt = np.ascontiguousarray(L4.kop(L4.u_left(j * PI / 16)[0])[0]); m2, _ = orth_dev(Mt); mn = arb(m2).sqrt(); aM = nb_ub(Mt)[2]
        G2, eT_ = two_sided(Mt, G, Mt.T, aM, aM, mn, mn); del G, Mt; G = 0.5 * (G2 + G2.T); del G2
        eG = arb(eT_) + mn * mn * eG + arb(U) * arb(fro_ub(G)); info.update(Mt_norm2=m2, aM=aM)
    import a116_lib as L6
    tg, jj = (cn[:2], int(cn.split('|')[1])) if '|' in cn else (None, 0)
    wp = f'{L6.S0}/n00/L.bin' if cn == '000' else ('/tmp/ym35/a116/n10t/L.bin' if cn == '100' else L6.wit(tg, jj))
    L = L6.ld(wp); Ls = 0.5 * (L + L.T); eL = 2 * arb(U) * arb(fro_ub(L)); del L; Ac = G + Ls; del G, Ls
    eAc = up((eG + eL + arb(U) * arb(fro_ub(Ac))) * SAFE); info.update(witness=wp, eG=up(eG), eps_A=eAc, froA=fro_ub(Ac))
    Ac.tofile(f'{SC}/A_{fsafe(cn)}.bin'); json.dump(info, open(jn, 'w'), indent=1); log('assemble', json.dumps(info))
# ---------------------------------------------------------------- LMI
def stage_lmi(cn, L):
    key = f'{L}|{cn}'; fn = f'{SC}/lmi.jsonl'
    if os.path.exists(fn) and any(json.loads(l)['key'] == key for l in open(fn)): return
    import a116_lib as L6, a140_psi_term as P
    JA, JB = LAYERS[L]; Cc = {'000': (f'{L6.S0}/G_00.bin', f'{L6.S0}/n00/L.bin', 2.0), '100': (f'{L6.S0}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 2.0)}
    for t in ('01', '11'):
        for jj in (JA, JB): Cc[f'{t}|{jj}'] = (L6.gt(t, jj), L6.wit(t, jj), 1.0)
    E, r = L6.basis(Cc); Pr = np.ascontiguousarray(E[:, :r]); del E; gc.collect()
    a117 = json.load(open(os.path.join(HERE, LFILE[L]))); bst = a117['res'][a117['best']]; assert a117['rank'] == r
    dL = P.LAY[(JA, JB)][2]; mp = bst['m'] - dL - ETA; Lp = bst['Lam'] - dL - ETA; dd = Lp - mp
    Pm = Pr @ Pr.T; Pm, exP = herm_sym(Pm); eP = up((cdot(r) * arb(nb_ub(Pr)[2]) * arb(fro_ub(Pr)) + arb(exP)) * SAFE); fP = fro_ub(Pm); del Pr
    info = json.load(open(f'{SC}/A_{fsafe(cn)}.json')); Z = np.fromfile(f'{SC}/A_{fsafe(cn)}.bin').reshape(n, n); fA = info['froA']
    Z += dd * Pm; del Pm; Z[np.diag_indices(n)] -= Lp
    eZ = 2 * arb(U) * (arb(fA) + arb(dd) * arb(fP) + arb(Lp) * arb(n).sqrt()) + arb(U) * arb(dd) * arb(fP)
    eps = up((arb(info['eps_A']) + arb(dd) * arb(eP) + eZ) * SAFE)
    lf = float(sl.eigvalsh(Z, subset_by_index=[0, 0], check_finite=False)[0]); cert = lam_min_lb(Z, 1e-6, lf=lf); del Z
    margin = lo(arb(cert['lb']) - arb(eps)); ver = a117.get('lmi_verify_min_eig', {}).get(cn)
    row = dict(key=key, layer=L, corner=cn, r=r, m=bst['m'], Lam=bst['Lam'], delta_L=dL, ETA=ETA, m_prime=mp, Lam_prime=Lp, lmin_float=lf, lb=cert['lb'], eps=eps, margin=margin, ok=margin > 0,
               cert=cert, a117_hard_lmin_at_m_Lam=ver, eps_A=info['eps_A'], eP=eP, at=time.strftime('%Y-%m-%dT%H:%M:%S%z'), rss_MiB=rss(), memavail_MiB=mem())
    open(fn, 'a').write(json.dumps(row) + '\n'); log('lmi', json.dumps(row))
# ---------------------------------------------------------------- driver
def stage_run(only=None):
    me = [sys.executable, '-P', os.path.abspath(__file__)]
    allc = sorted(set(cn for L in LAYERS for cn in corners(L)), key=lambda x: (cn_info(x)[0], cn_info(x)[1]))
    for tag in TAGS:
        cns = [cn for cn in allc if cn_info(cn)[0] == tag]
        if all(os.path.exists(f'{SC}/A_{fsafe(cn)}.json') for cn in cns): continue
        if subprocess.run(me + ['tcorner', tag]).returncode: log('FAILED tcorner', tag); return 1
        for cn in cns:
            if subprocess.run(me + ['assemble', cn]).returncode: log('FAILED assemble', cn); return 1
        if all(os.path.exists(f'{SC}/A_{fsafe(cn)}.json') for cn in cns) and os.path.exists(f'{SC}/F_{tag}.bin'): os.remove(f'{SC}/F_{tag}.bin')
    for L in LAYERS:
        for cn in corners(L):
            if subprocess.run(me + ['lmi', cn, L]).returncode: log('FAILED lmi', cn, L); return 1
    log('driver done'); return 0
def stage_combine():
    import a146_arb_inputs as A, a150_rest_cert as R5, inspect
    rows = {json.loads(l)['key']: json.loads(l) for l in open(f'{SC}/lmi.jsonl')}
    B5 = {(b['JA'], b['JB']): b for b in json.load(open(os.path.join(HERE, 'a150_rest.json')))['E_L']}
    MC_, LC_, per = {}, {}, {}
    for L, (JA, JB) in LAYERS.items():
        rs = [rows.get(f'{L}|{cn}') for cn in corners(L)]; ok = all(r_ is not None and r_['ok'] for r_ in rs)
        dE = arb(B5[(JA, JB)]['dev_fro_ub']); mp, Lp = rs[0]['m_prime'], rs[0]['Lam_prime']
        kap = arb(Lp) * dE + (arb(Lp) - arb(mp)) * (2 * dE + dE * dE)
        MC_[L] = lo(arb(mp) - kap) if ok else None; LC_[L] = lo(arb(Lp) - kap) if ok else None
        per[L] = dict(ok=ok, m_prime=mp, Lam_prime=Lp, kappa=up(kap), m_cert=MC_[L], Lam_cert=LC_[L], min_margin=min(r_['margin'] for r_ in rs if r_), corners={r_['corner']: r_['margin'] for r_ in rs if r_})
    assert all(per[L]['ok'] for L in LAYERS), per
    A.MCERT151 = MC_; A.LCERT151 = LC_
    srcR = inspect.getsource(R5.stage_combine)
    o1 = "(\"s2 = (arb.pi() / 64) ** 2 / 8; ERR =\""; assert srcR.count(o1) == 1
    srcR = srcR.replace(o1, "(\"mm = arb(b['m']) - arb(dL); LL = arb(b['Lam']) - arb(dL)\", \"mm = arb(MCERT151[nm]); LL = arb(LCERT151[nm])\"),\n            " + o1)
    o2 = "os.path.join(HERE, 'a150_rest.json')"; assert srcR.count(o2) == 1; srcR = srcR.replace(o2, "OUT151"); assert srcR.startswith('def stage_combine():'); srcR = 'def combine151():' + srcR[len('def stage_combine():'):]
    os.makedirs(f'{SC}/comb', exist_ok=True)
    for f_ in ('orth.json', 'basis.jsonl'): open(f'{SC}/comb/{f_}', 'w').write(open(f'/tmp/ym35/a150/{f_}').read())
    R5.SC = f'{SC}/comb'; R5.OUT151 = f'{SC}/comb/a150_style.json'; exec(compile(srcR, 'a150 combine (a151 patched)', 'exec'), R5.__dict__); R5.combine151()
    d_ = json.load(open(R5.OUT151)); out = dict(addendum=151, tag='U(1)-false', ETA=ETA, layers=per, surplus=d_['results'], a150_inputs=dict(FAC=d_['FAC'], M_used=d_['M_used'], err_alias_used=d_['err_alias_used']),
                                               generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(os.path.join(HERE, 'a151_lmi_poly.json'), 'w'), indent=1); log('A151', json.dumps({k: v['layers'] for k, v in d_['results'].items()}))
if __name__ == '__main__':
    st = sys.argv[1]; log('start', st, sys.argv[2:])
    if st == 'phtest': stage_phtest()
    elif st == 'tcorner': stage_tcorner(sys.argv[2])
    elif st == 'assemble': stage_assemble(sys.argv[2])
    elif st == 'lmi': stage_lmi(sys.argv[2], sys.argv[3])
    elif st == 'run': sys.exit(stage_run())
    elif st == 'combine': stage_combine()
    log('done', st)
