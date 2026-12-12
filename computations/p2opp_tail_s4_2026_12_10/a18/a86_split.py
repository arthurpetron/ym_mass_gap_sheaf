"""A86 surgical-split copy: machinery (centre / leafdata / proc) identical to a85_global_tube.py up to the tile loop; the tile loop is replaced by a targeted leaf split (see SPLIT section below). A85 resume copy (paths -> /tmp/ym35/a85; tiles 6_0, 7_0 split 2x2 into sub-tiles 6_0.ij / 7_0.ij, each checkpointed; leaf acceptance identical). A84 resume copy (paths -> /tmp/ym35/a85; otherwise identical to a83_global_tube.py). A83 resume copy of a82_global_tube.py (identical leaf acceptance; additionally stores centre residual ||T v - lam v||/||v|| and ||T||_F for a83_tube_certify.py).
A82 Thrust 2 (a82_global_tube.py): RESUMABLE global 4D complex-tube cover of the 1/32 fundamental tube Delta_2D x [0, ETA] x [-ETA, ETA] (eta = 0.20),
tile-by-tile over [0,pi] x [0,pi/2] (tiles TILE x TILE, tiles meeting Delta_2D = {0 <= t1 <= t0, t0 + t1 <= pi} in positive area only), checkpointed per completed tile.
U(1)-false.  Leaf acceptance and all A81 lemmas unchanged (a81_tube_pilot.py: Cholesky upper/lower bounds, anisotropic Local-Taylor, Kato; rigorous* (float) in use).
NEW (proved):
 (K1) KATO PROJECTION-PERTURBATION LEMMA.  On a leaf B_i with centre z_i, contour Gamma_i = {|zeta - lam_i| = rho_i}, certified s_i <= inf_Gamma sigma_min(zeta - T(z_i)),
   and Delta_i >= sup_{z in B_i} ||T(z) - T(z_i)||_2 with Delta_i < s_i:  P(z) - P(z_i) = (1/2 pi i) oint R(zeta,z)(T(z)-T(z_i))R(zeta,z_i) dzeta, ||R(.,z_i)|| <= 1/s_i,
   ||R(.,z)|| <= 1/(s_i - Delta_i) (Neumann), length 2 pi rho_i  =>  ||P(z) - P(z_i)||_2 <= eps_P(B_i) := rho_i Delta_i / (s_i (s_i - Delta_i)).
 (K2) EIGENVALUE-ENCLOSURE LEMMA.  (lam(z) - lam_i) P(z) = (1/2 pi i) oint (zeta - lam_i)[R(zeta,z) - R(zeta,z_i)] dzeta (the z_i term vanishes: simple eigenvalue),
   ||P(z)|| >= 1  =>  |lam(z) - lam_i| <= dlam(B_i) := rho_i eps_P(B_i).
 (BC) CERTIFIED BRANCH-CONTINUITY LEMMA.  If B_i meets B_j (z_* in both), P_i(z_*), P_j(z_*) are rank-1 spectral projections of the SAME T(z_*) for the unique eigenvalue in
   Gamma_i resp. Gamma_j.  If they belonged to different eigenvalues, P_i P_j = P_j P_i = 0, and for x = P_i x != 0: (P_i - P_j) x = x, so ||P_i - P_j||_2 >= 1.  Hence either
   (a) ||P_i(z_i) - P_j(z_j)||_2 + eps_P(B_i) + eps_P(B_j) < 1, or
   (b) |lam_i - lam_j| + dlam(B_j) < rho_i (lam_j(z_*) lies in the open disc of Gamma_i, which holds exactly one eigenvalue of T(z_*)), or the symmetric (b')
   forces the SAME eigenvalue (simple) and P_i(z_*) = P_j(z_*).  ||P_i(z_i) - P_j(z_j)||_2 is computed EXACTLY as the norm of a rank-2 product (QR of the m x 2 factors).
   A connected certified-same-branch adjacency graph containing a leaf on which the branch is the real-axis Perron eigenvalue certifies ONE analytic branch on the union.
 (M) LEAF-WIDE M00 BOUND.  M00(z) = ||W||^2 ||Z00(z)||_F, Z00 = (1+c) P - X^7, X = T/lam (A79/A81 definition).  On B_i, with Delta_F >= sup ||T(z)-T(z_i)||_F (Local-Taylor with
   Frobenius norms of the derivatives and of the harmonics A_q, same lemma in the Frobenius norm), tau >= ||T(z_i)||_2 (Cholesky upper bound), mu = |lam_i| - dlam:
   ||P(z) - P_i||_F <= sqrt(2) eps_P (rank <= 2);  ||T^7 - T_i^7||_F <= sum_k ||T||^k ||E||_F ||T_i||^(6-k) <= 7 (tau + Delta)^6 Delta_F;
   ||X^7 - X_i^7||_F <= 7 (tau+Delta)^6 Delta_F / mu^7 + ||X_i^7||_F |lam_i|^7 * 7 dlam / mu^8;
   sup_B M00 <= ||W||^2 (||Z_i||_F + (1+c) sqrt(2) eps_P + [X^7 term] + float slack).
Float caveat: everything is float64 (rigorous* (float)), not arb; ||W||^2 = 4.1114 from A64."""
import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
from scipy.linalg import blas, lapack
from scipy.sparse.linalg import eigsh, LinearOperator
import a80_chol_cert_lib as L80
C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time(); pi = math.pi; EPS = 2.220446049250313e-16
OUTD = os.environ.get('OUT82', '/tmp/ym35/a86'); WALLCAP = float(os.environ.get('WALLCAP', '1800')); NMAX = int(os.environ.get('NMAX', '24'))
ETA = float(os.environ.get('ETA', '0.2')); TILE = float(os.environ.get('TILE', repr(pi / 8))); CK = os.path.join(OUTD, 'tube_ckpt.json'); VD = os.path.join(OUTD, 'vecs')
os.makedirs(VD, exist_ok=True)
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b]; HL = harm_list(b); NQ = len(HL); M2 = m * m
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
NUQ = [(q, op00rep[REPS[r]]) for q, r, gi in HL if tuple(q) != (0, 0)]
GAM = 2 * (m + 2) * EPS / (1 - (m + 2) * EPS); L80.m = m; L80.GAM = GAM
NCH = 32; LCH = -(-M2 // NCH); SF = os.path.join(OUTD, 'Astack.bin')
tp = time.time(); AF = np.zeros(NQ)
with open(SF, 'wb') as f:
    f.truncate(NCH * NQ * LCH * 16)
    for j, (q, r, gi) in enumerate(HL):
        A = image(gi, r, b).reshape(-1); AF[j] = float(np.linalg.norm(A))
        for c in range(NCH):
            seg = A[c * LCH:(c + 1) * LCH]; f.seek(((c * NQ + j) * LCH) * 16); f.write(seg.tobytes())
        del A
log('STAGED', NQ, round(time.time() - tp, 1))
QQ = np.array([q for q, r, gi in HL], float)
NUQF = [(abs(q[0]), abs(q[1]), AF[j]) for j, (q, r, gi) in enumerate(HL) if tuple(q) != (0, 0)]   # Frobenius analogue of NUQ (exact ||A_q||_F)
QF = [q for q, r, gi in HL if tuple(q) != (0, 0)]
def weights(spec):
    x0, x1, y0, y1 = spec; e = np.exp(1j * (QQ[:, 0] * (x0 + 1j * y0) + QQ[:, 1] * (x1 + 1j * y1)))
    return np.array([e, 1j * QQ[:, 0] * e, 1j * QQ[:, 1] * e, -QQ[:, 0] ** 2 * e, -QQ[:, 0] * QQ[:, 1] * e, -QQ[:, 1] ** 2 * e])
KS = ('T', 'd0', 'd1', 'd00', 'd01', 'd11')
def build_new(spec):
    Wm = weights(spec); out = np.empty((6, M2), complex)
    with open(SF, 'rb') as f:
        for c in range(NCH):
            n = min(LCH, M2 - c * LCH); f.seek(c * NQ * LCH * 16); buf = np.frombuffer(f.read(NQ * LCH * 16), complex).reshape(NQ, LCH)
            out[:, c * LCH:c * LCH + n] = Wm @ buf[:, :n]; del buf
    errs = 4 * (NQ + 4) * EPS * (np.abs(Wm) @ AF)
    return {k: out[i].reshape(m, m) for i, k in enumerate(KS)}, dict(zip(KS, map(float, errs)))
def chol_upper(Dm):
    G = blas.zherk(1.0, Dm, trans=2, lower=0); DF2 = float(np.linalg.norm(Dm)) ** 2 * 1.01
    op = LinearOperator((m, m), matvec=lambda v: ((Dm @ v).conj() @ Dm).conj(), dtype=complex)
    est = float(eigsh(op, k=1, which='LA', tol=1e-9, return_eigenvectors=False, maxiter=3000)[0]); tau = 1e-6
    while tau < 1:
        c = math.sqrt(max(est, 0.0)) * (1 + tau) + 1e-300; H = -G; H[np.diag_indices(m)] += c * c
        U, info = lapack.zpotrf(H, lower=0, clean=1, overwrite_a=1)
        if info == 0:
            UF2 = float(np.linalg.norm(U)) ** 2 * 1.01; delta = GAM * (DF2 + UF2) + EPS * (DF2 + math.sqrt(m) * c * c)
            return math.sqrt(c * c + delta)
        tau *= 10
    return math.sqrt(DF2)
def wts(y): return [(abs(q[0]), abs(q[1]), a * math.exp(-(q[0] * y[0] + q[1] * y[1]))) for q, a in NUQ]
def wtsF(y): return [(k0, k1, a * math.exp(-(q[0] * y[0] + q[1] * y[1]))) for (k0, k1, a), q in zip(NUQF, QF)]
def D_an(W, n, r0, r1):
    s = r0 * n['d0'] + r1 * n['d1'] + 0.5 * (r0 * r0 * n['d00'] + 2 * r0 * r1 * n['d01'] + r1 * r1 * n['d11'])
    for k0, k1, a in W:
        k = k0 * r0 + k1 * r1; s += a * (math.expm1(k) - k - 0.5 * k * k)
    return s
def bis(f, lo=0.0, hi=1.0):
    for _ in range(60):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
NEV = [0]
def centre(z, lam_prev):
    tp = time.time(); Dm, er = build_new(z); T = Dm['T'].copy()
    if lam_prev is None: lam_prev = np.linalg.eigvalsh(0.5 * (T + T.conj().T))[-1] + 0j
    lam, gap, uu, vv = L80.eig0(T, lam_prev); rho = 0.5 * gap
    n = {k: chol_upper(Dm[k]) + er[k] for k in KS[1:]}
    nF = {k: float(np.linalg.norm(Dm[k])) * (1 + 1e-12) + er[k] for k in KS[1:]}
    tau = chol_upper(T) + er['T']; del Dm
    err = max(10 * m * EPS * (float(np.linalg.norm(T)) + abs(lam) + rho), er['T'] + 10 * m * EPS * (abs(lam) + rho))
    nodes, traj, tn = L80.contour_adaptive(T, lam, rho, NMAX); s = traj[-1]['s_arc'] - err
    RES = float(np.linalg.norm(T @ vv - lam * vv)) / float(np.linalg.norm(vv)); TFn = float(np.linalg.norm(T))
    X = T / lam; X2 = X @ X; X4 = X2 @ X2; X7 = X4 @ X2 @ X; del X, X2, X4
    X7F = float(np.linalg.norm(X7)); Zm = (1 + C0c) * np.outer(vv, uu) / (uu @ vv) - X7; ZF = float(np.linalg.norm(Zm)); del Zm, X7, T
    NEV[0] += 1; vid = '%s/c%05d_%d.npy' % (VD, NEV[0], os.getpid())
    nv = (uu @ vv); np.save(vid, np.stack([vv, uu / nv]))   # P = v u^T with u^T v = 1 (u: left eigvec, transpose pairing as in Z00)
    return dict(z=list(z), lam=[lam.real, lam.imag], rho=rho, s=s, n=n, nF=nF, tau=tau, X7F=X7F, ZF=ZF, res=RES, TF=TFn, M00c=WN2 * ZF, vec=vid, sec=time.time() - tp)
def leafdata(c, hw):
    if c['s'] <= 0: return None
    r0 = math.hypot(hw[0], hw[2]); r1 = math.hypot(hw[1], hw[3]); y = (c['z'][2], c['z'][3])
    d = D_an(wts(y), c['n'], r0, r1)
    if not d < c['s'] * (1 - 1e-9): return None
    s, rho = c['s'], c['rho']; epsP = rho * d / (s * (s - d)); dlam = rho * epsP; lam = abs(complex(*c['lam'])); mu = lam - dlam
    dF = D_an(wtsF(y), c['nF'], r0, r1)
    if mu > 0:
        x7 = 7 * (c['tau'] + d) ** 6 * dF / mu ** 7 + c['X7F'] * lam ** 7 * 7 * dlam / mu ** 8
        M00b = WN2 * (c['ZF'] * (1 + 1e-10) + (1 + C0c) * math.sqrt(2) * epsP + x7 + 1e-10)
    else: x7 = M00b = float('inf')
    return dict(d=d, epsP=epsP, dlam=dlam, dF=dF, X7term=x7, M00b=M00b)
def proc(box, lam_prev, depth, leaves, cents):
    if time.time() - t00 > WALLCAP: raise TimeoutError
    z = tuple(0.5 * (a + b_) for a, b_ in box); hw = [0.5 * (b_ - a) for a, b_ in box]
    c = centre(z, lam_prev); cents.append(c); ld = leafdata(c, hw)
    log('C', depth, [round(v, 4) for v in z], 'rho %.4f s %.4f M00c %.3f' % (c['rho'], c['s'], c['M00c']), 'ok eP %.3g M00b %.3f' % (ld['epsP'], ld['M00b']) if ld else 'split', round(c['sec'], 1))
    if ld:
        leaves.append(dict(box=[list(x) for x in box], c=len(cents) - 1, **ld)); return
    def okh(h):
        if c['s'] <= 0: return False
        hh = [min(a, h) for a in hw]; return D_an(wts((z[2], z[3])), c['n'], math.hypot(hh[0], hh[2]), math.hypot(hh[1], hh[3])) < c['s'] * (1 - 1e-9)
    hstar = max(bis(okh, 0.0, max(hw)), 0.15 * min(hw))
    ns = [max(1, math.ceil(a / (0.85 * hstar))) if a > hstar else 1 for a in hw]
    if all(v == 1 for v in ns): ns[int(np.argmax(hw))] = 2
    E = [[a + (b_ - a) * k / nn for k in range(nn)] + [b_] for (a, b_), nn in zip(box, ns)]
    for ii in np.ndindex(*ns):
        proc([(E[j][ii[j]], E[j][ii[j] + 1]) for j in range(4)], complex(*c['lam']), depth + 1, leaves, cents)
# ---- A86 SURGICAL SPLIT.  For each target leaf (global index in checkpoint enumeration order) bisect it in a chosen set of coordinates (default: the two real/imag
# coordinates of the complex direction whose halving gives the smaller predicted Local-Taylor d with the parent centre's derivative bounds), evaluate each child centre
# (same centre() / leafdata() acceptance as A82-A85; a non-accepted child is refined by the unchanged recursive proc()), and REPLACE the parent leaf in its tile entry by its
# children.  The children are an exact partition of the parent box (bisection), so the tile's exact leaf partition is preserved (re-verified by a86_tube_verify.py).
TG = [int(v) for v in os.environ.get('TARGETS', '').split(',') if v]
ck = json.load(open(CK)); LVi = []
for tid, t in ck['done'].items():
    for k, l in enumerate(t['leaves']): LVi.append((tid, k))
plan = []
for gi in TG:
    tid, k = LVi[gi]; t = ck['done'][tid]; l = t['leaves'][k]; c = t['cents'][l['c']]; hw = [0.5 * (bb - a) for a, bb in l['box']]; y = (c['z'][2], c['z'][3])
    mode = os.environ.get('MODE', 'pair')
    if mode == 'all': S = [0, 1, 2, 3]
    else:
        p0 = D_an(wts(y), c['n'], 0.5 * math.hypot(hw[0], hw[2]), math.hypot(hw[1], hw[3])); p1 = D_an(wts(y), c['n'], math.hypot(hw[0], hw[2]), 0.5 * math.hypot(hw[1], hw[3]))
        S = [0, 2] if p0 <= p1 else [1, 3]
    plan.append((gi, tid, k, S))
log('PLAN', [(gi, tid, S) for gi, tid, k, S in plan])
newleaves = {}; nev = 0
for gi, tid, k, S in plan:
    t = ck['done'][tid]; l = t['leaves'][k]; box = l['box']; c = t['cents'][l['c']]; kids = []
    for bits in np.ndindex(*([2] * len(S))):
        cb = [list(x) for x in box]
        for j, bt in zip(S, bits):
            a, bb = box[j]; mid = 0.5 * (a + bb); cb[j] = [a, mid] if bt == 0 else [mid, bb]
        lv, cs = [], []; proc([tuple(x) for x in cb], complex(*c['lam']), 1, lv, cs); nev += len(cs)
        base = len(t['cents']); t['cents'].extend(cs)
        for x in lv: x['c'] += base; x['split_from'] = gi; kids.append(x)
    newleaves[(tid, k)] = kids; t['n_eval'] += 0
    log('SPLIT_DONE', gi, tid, 'S', S, 'children', len(kids), 'M00b', [round(x['M00b'], 2) for x in kids], 'd/s', [round(x['d'] / t['cents'][x['c']]['s'], 3) for x in kids])
for tid, t in ck['done'].items():
    out = []
    for k, l in enumerate(t['leaves']):
        out.extend(newleaves.get((tid, k), [l]))
    added = sum(len(v) for (tt, kk), v in newleaves.items() if tt == tid)
    t['n_eval'] = len(t['cents']); t['leaves'] = out
json.dump(ck, open(CK + '.tmp', 'w')); os.replace(CK + '.tmp', CK)
os.remove(SF)
r_ = resource.getrusage(resource.RUSAGE_SELF); log('RUN_DONE new_evals %d maxrss_MiB %.0f' % (nev, r_.ru_maxrss / 1024))
