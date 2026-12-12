"""A68 Goal 1: interior 1D Complex-Linear Cauchy-FFT (A49 theorem) along an ARBITRARY integer direction u = (u0, u1) (a66_cauchy1d.py generalised).
Parametrisation (exact): t(z) = t* + z (u0, u1), z complex, so d/dz = u0 d_0 + u1 d_1 =: D_u  and  d^2/dz^2 = u0^2 d_0^2 + 2 u0 u1 d_0 d_1 + u1^2 d_1^2.
For u = (1, 1): D_+ = d_0 + d_1, D_+^2 = d_0^2 + 2 d_0 d_1 + d_1^2.
T(t) = sum_{85 q} A_q e^{i q.t} (A61 2D harmonics, A56 D4 images via a62_common)  =>  T_b(t* + z u) = sum_{s} B_{s,b} e^{i s z},  s = q.u = q0 u0 + q1 u1,
B_{s,b} = sum_{q: q.u = s} A_{q,b} e^{i q.t*};  B_{-s} = B_s^* (A61 Hermiticity A_{-q} = A_q^*), so only s = 0..SMAX are stored (SMAX = max |q.u|; 12 for u = (1,1)).
Memory: B_s slots are kept on disk (/tmp/ym35/a68/<tag>/B.bin) and streamed one slot at a time in T(z) (1 GiB AS cap; b00 has 1468^2 entries).
Everything else (Cauchy-DFT on |z| = r, Perron projector, L_psi exact harmonics for n < NL, ||W||^2 ||Zhat_n||_F for NL <= n < N, aliasing, tails,
M_R = ||W||^2 M_Z crude disc bound with D_op(R) = sum_s (e^{|s| R} - 1) nu_s) is IDENTICAL to a66_cauchy1d.py; for u = (1,0) it reproduces A66.
usage: a68_cauchy_dir.py tag t0 t1 N NL Rfrac rho KPDIR BTAG u0,u1   rigorous* (float), U(1)-false (caveats: A64 ||W||^2 = 4.1114, -tau/n shift in the sanity diff)"""
import sys, os, gc, math, json, time
tag, T0, T1, N, NL, RF, RHO, KP, BT = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7]), sys.argv[8], sys.argv[9]
UD = tuple(int(x) for x in sys.argv[10].split(','))
os.environ['DATA25'] = KP; os.environ['BTAG'] = BT
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *           # keys, sizes, harm_list, image, BM, BL, off, tot, REPS
import scipy.linalg as sl
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
import common25 as C25
n = C25.n; dq = 14; C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time()
OUT = '/tmp/ym35/a68/' + tag; os.makedirs(OUT, exist_ok=True)
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nb = len(keys); b00 = keys.index((0, 0)) if (0, 0) in keys else [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0']); kh = BL.kh
A4s = []; 
for b in range(nb):
    I = BL.BLK[keys[b]]; A4 = np.array(np.unravel_index(I, (dq,) * 4)); rest = [a for a in range(4) if a != S0]
    A4s.append((np.ravel_multi_index(A4[rest], (dq,) * 3), A4[S0], kh[I]))
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
# ---------- pass 1: per block 1D coefficients B_{q0}, center data, norms ----------
SM = max(abs(q[0] * UD[0] + q[1] * UD[1]) for q, r_, gi_ in harm_list(0)); NSL = SM + 1
for b in range(nb): assert max(abs(q[0] * UD[0] + q[1] * UD[1]) for q, r_, gi_ in harm_list(b)) <= SM
BF = open(OUT + '/B.bin', 'w+b'); boff = np.concatenate([[0], np.cumsum([NSL * m * m for m in sizes])]).astype(np.int64); BF.truncate(int(boff[-1]) * 16)
def Bget(b, s):
    m = sizes[b]; BF.seek((int(boff[b]) + s * m * m) * 16); return np.frombuffer(BF.read(m * m * 16), complex).reshape(m, m)
def Bput(b, s, X):
    m = sizes[b]; BF.seek((int(boff[b]) + s * m * m) * 16); BF.write(np.ascontiguousarray(X, dtype=complex).tobytes())
def Tz(b, z):
    X = Bget(b, 0).copy()
    for s in range(1, NSL):
        Y = Bget(b, s); X += Y * np.exp(1j * s * z); X += Y.conj().T * np.exp(-1j * s * z); del Y
    return X
log('direction', UD, 'SMAX', SM)
cen = []; nu2d = []
for b in range(nb):
    m = sizes[b]; h2 = []; acc = {}
    for q, r, gi in harm_list(b):
        s = q[0] * UD[0] + q[1] * UD[1]
        A = image(gi, r, b)
        if s >= 0:
            ph = np.exp(1j * (q[0] * T0 + q[1] * T1))
            if s in acc: acc[s] += A * ph
            elif m * m * 16 * (len(acc) + 1) < 1.2e8: acc[s] = A * ph
            else:
                X = Bget(b, s) + A * ph; Bput(b, s, X); del X
        if q != (0, 0):
            src_ = BM[gi][b][0]
            a_op = op00rep[REPS[r]] if (b == b00 and src_ == b00) else min(float(np.linalg.norm(A)), float(np.sqrt(np.abs(A).sum(0).max() * np.abs(A).sum(1).max())))
            h2.append((abs(q[0]) + abs(q[1]), a_op, float(np.linalg.norm(A))))
        del A
    for s, X in acc.items():
        Y = Bget(b, s) + X; Bput(b, s, Y); del Y
    del acc; BF.flush()
    B0 = Bget(b, 0); herr0 = float(np.abs(B0 - B0.conj().T).max()); del B0
    T = Tz(b, 0.0); herr = float(np.abs(T - T.conj().T).max()); T = 0.5 * (T + T.conj().T)
    if b == b00:
        w, V = np.linalg.eigh(T); v0 = V[:, -1].copy(); del V
    else: w = np.linalg.eigvalsh(T)
    nuq = {}; fq = {}
    for s in range(1, NSL):
        X = Bget(b, s)
        nuq[s] = nuq[-s] = float(np.linalg.norm(X, 2)) * (1 + 1e-13) if b == b00 else min(float(np.linalg.norm(X)), float(np.sqrt(np.abs(X).sum(0).max() * np.abs(X).sum(1).max())))
        fq[s] = fq[-s] = float(np.linalg.norm(X)); del X
    cen.append(dict(b=b, m=m, op=float(np.abs(w).max()), F7=float(np.sqrt(np.sum(np.abs(w) ** 14))), l0=float(w[-1]), l1=float(w[-2]) if m > 1 else -1e9, nuq=nuq, fq=fq,
                    herm_err=max(herr, herr0)))
    nu2d.append(h2); del T
    if b % 30 == 0: log('p1 blk', b, m)
BF.flush()
l0, l1 = cen[b00]['l0'], cen[b00]['l1']; g = l0 - l1
def Mz(D_op, D_F, R):
    d00 = D_op(b00, R)
    if not d00 < g / 2: return None
    lam_lo = l0 - d00; Pb = (g / 2) / (g / 2 - d00); tot2 = 0.0
    for x in cen:
        dop = D_op(x['b'], R); dF = D_F(x['b'], R); tau = x['op']; F7 = x['F7'] + (dF * ((tau + dop) ** 7 - tau ** 7) / dop if dop > 0 else 0.0)
        zz = F7 / lam_lo ** 7 + ((1 + C0c) * Pb if x['b'] == b00 else 0.0); tot2 += zz * zz
    return dict(M_Z=math.sqrt(tot2), M_R=WN2 * math.sqrt(tot2), D00=d00, lam_lo=lam_lo, Pb=Pb)
D1op = lambda b, R: sum(math.expm1(abs(s) * R) * cen[b]['nuq'][s] for s in cen[b]['nuq'])
D1F = lambda b, R: sum(math.expm1(abs(s) * R) * cen[b]['fq'][s] for s in cen[b]['fq'])
D2op = lambda b, R: sum(math.expm1(k * R) * a for k, a, f in nu2d[b])
D2F = lambda b, R: sum(math.expm1(k * R) * f for k, a, f in nu2d[b])
def bis(f, lo=0.0, hi=3.0):
    for _ in range(80):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
Rloc1 = bis(lambda R: 2 * D1op(b00, R) < g); Rloc2 = bis(lambda R: 2 * D2op(b00, R) < g)
R = RF * Rloc1; r = RHO * R; MZ1 = Mz(D1op, D1F, R); MR = MZ1['M_R']
log('CENTER l0', l0, 'l1', l1, 'g00', g, 'Rloc1(dir)', Rloc1, 'Rloc2(linf 2D)', Rloc2, 'R', R, 'r', r, 'MZ1', json.dumps(MZ1))
# ---------- center Z(t*) (exact, Hermitian) ----------
ZC = open(OUT + '/Zc.bin', 'w+b'); ZC.truncate(tot * 16)
for b in range(nb):
    T = Tz(b, 0.0); T = 0.5 * (T + T.conj().T); X = T @ T; X = X @ T; X = X @ X; X = X @ T
    Z = -X / l0 ** 7
    if b == b00: Z = Z + (1 + C0c) * np.outer(v0, v0.conj())
    ZC.seek(int(off[b]) * 16); ZC.write(np.ascontiguousarray(Z).tobytes()); del T, X, Z
ZC.flush(); log('center Z done')
# ---------- pass 2: Cauchy-DFT on |z| = r ----------
H2 = N // 2; zj = r * np.exp(2j * np.pi * np.arange(H2 + 1) / N); W_ = np.exp(-2j * np.pi / N); NS = list(range(N))
cf = np.zeros((N, H2 + 1), complex); cg = np.zeros((N, H2 + 1), complex)
for a in NS:
    for j in range(H2 + 1):
        cf[a, j] = W_ ** (j * a) / N
        if 0 < j < H2: cg[a, j] = W_ ** (-j * a) / N
FO = {k: open(f'{OUT}/Z{k}.bin', 'w+b') for k in range(1, NL)}
for f in FO.values(): f.truncate(tot * 16)
fro2 = np.zeros(N); herm2 = np.zeros(N); lam = np.zeros(H2 + 1, complex); perron = []
order = [b00] + [b for b in range(nb) if b != b00]
for bi, b in enumerate(order):
    m = sizes[b]; fz = open(OUT + '/zj.tmp', 'w+b'); fh = open(OUT + '/zh.tmp', 'w+b')
    def put(j, Zm): fz.seek(j * m * m * 16); fz.write(np.ascontiguousarray(Zm).tobytes()); fh.seek(j * m * m * 16); fh.write(np.ascontiguousarray(Zm.conj().T).tobytes())
    if b == b00: v = v0.astype(complex); u = v.conj().copy(); sig = l0
    for j in range(H2 + 1):
        T = Tz(b, zj[j]); X = T @ T; X = X @ T; X = X @ X; X = X @ T
        if b == b00:
            for it in range(10):
                lu = sl.lu_factor(T - sig * np.eye(m), check_finite=False)
                v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
                lm = (u @ (T @ v)) / (u @ v); rr = float(np.linalg.norm(T @ v - lm * v)); rl = float(np.linalg.norm(u @ T - lm * u)); sig = lm
                if rr < 1e-13 * abs(lm) and rl < 1e-13 * abs(lm): break
            lam[j] = lm; P = np.outer(v, u) / (u @ v)
            perron.append(dict(j=j, lam=[lm.real, lm.imag], res_right=rr, res_left=rl, dist_l0=float(abs(lm - l0)), P2_minus_P=float(np.abs(P @ P - P).max()), iters=it + 1))
            put(j, (1 + C0c) * P - X / lm ** 7); del P
        else: put(j, X / (-lam[j] ** 7))
        del T, X
    fz.flush(); fh.flush(); ch = max(8, int(1.5e8 / (16 * m * (2 * (H2 + 1) + N))))
    for i0 in range(0, m, ch):
        i1 = min(m, i0 + ch); c_ = i1 - i0; Zr = np.empty((H2 + 1, c_, m), complex); Zc = np.empty((H2 + 1, c_, m), complex)
        for j in range(H2 + 1):
            fz.seek((j * m * m + i0 * m) * 16); Zr[j] = np.frombuffer(fz.read(c_ * m * 16), complex).reshape(c_, m)
            fh.seek((j * m * m + i0 * m) * 16); Zc[j] = np.frombuffer(fh.read(c_ * m * 16), complex).reshape(c_, m)
        Y = np.tensordot(cf, Zr, 1) + np.tensordot(cg, Zc, 1); del Zr, Zc
        for a in NS:
            fro2[a] += np.vdot(Y[a], Y[a]).real
            if a in FO: FO[a].seek((int(off[b]) + i0 * m) * 16); FO[a].write(np.ascontiguousarray(Y[a]).tobytes())
        del Y
    fz.close(); fh.close(); os.remove(OUT + '/zj.tmp'); os.remove(OUT + '/zh.tmp')
    for a in FO:
        FO[a].flush(); FO[a].seek(int(off[b]) * 16); Yb = np.frombuffer(FO[a].read(m * m * 16), complex).reshape(m, m); herm2[a] += float(np.linalg.norm(Yb - Yb.conj().T)) ** 2; del Yb
    if b == b00: log('PERRON', json.dumps(perron[0]), json.dumps(perron[-1]))
    if bi % 30 == 0: log('p2 blk', bi, b, m)
assert max(p['dist_l0'] for p in perron) < g / 2
fro = np.sqrt(fro2); log('DFT done fro', fro[:8].tolist())
# ---------- pass 3: L_psi on Zhat_n (n < NL) and center ----------
def toG(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T)
    Gr = C25.dd.PVfull(Hr); del Hr; Gi = C25.dd.PVfull(Hi); del Hi; G, lk = C25.kreal(Gr, Gi); del Gr, Gi; return 0.5 * (G + G.T), lk
def Lpsi(F, psi):
    ph = phis_q(np.array([np.sin(psi), 0, np.cos(psi), 0]))[0]; H = np.zeros((n, n), complex)
    for b in range(nb):
        m = sizes[b]; F.seek(int(off[b]) * 16); Zb = np.frombuffer(F.read(m * m * 16), complex).reshape(m, m); ro, s0, khb = A4s[b]; va = ph[s0] * khb
        np.add.at(H, (ro[:, None], ro[None, :]), va[:, None] * (0.5 * (Zb + Zb.conj().T)) * va.conj()[None, :]); del Zb
    G, lk = toG(H); del H; return G, lk
def opn(X): e = np.linalg.eigvalsh(X); return float(max(abs(e[0]), abs(e[-1])))
def lmax(P): return float(sl.eigh(P, subset_by_index=[n - 1, n - 1], eigvals_only=True, check_finite=False)[0])
PS9 = 2 * np.pi * np.arange(9) / 9
def supL(F, k):
    lks = []
    for j, p in enumerate(PS9):
        G, lk = Lpsi(F, p); lks.append(lk); G.tofile(f'{OUT}/G{j}.bin'); del G
    ld = lambda j: np.fromfile(f'{OUT}/G{j}.bin').reshape(n, n)
    C0m = sum(ld(j) for j in range(9)) / 9; tot_ = opn(C0m); parts = [tot_]; del C0m
    # off-grid reconstruction check at psi = 0.4321
    pc = 0.4321; Gc, _ = Lpsi(F, pc); Rc = sum(ld(j) * (1 + 2 * sum(math.cos(mm * (pc - PS9[j])) for mm in range(1, 5))) / 9 for j in range(9)); rec = float(np.abs(Gc - Rc).max()); scl = float(np.abs(Gc).max()); del Gc, Rc
    for mm in range(1, 5):
        A = sum(ld(j) * (2 * math.cos(mm * PS9[j]) / 9) for j in range(9)); B = sum(ld(j) * (2 * math.sin(mm * PS9[j]) / 9) for j in range(9))
        P = A @ A; P += B @ B; del A, B; x = math.sqrt(max(lmax(P), 0.0)); del P; parts.append(x); tot_ += x
    gc.collect(); return dict(sup_psi=tot_, parts=parts, K_leak=max(lks), recon_abs=rec, recon_scale=scl)
coefL = {}
for k in range(1, NL):
    FO[k].flush(); coefL[k] = supL(FO[k], k); coefL[k]['herm_term'] = WN2 * math.sqrt(herm2[k]) / 2; log('L', k, json.dumps(coefL[k]))
# center sanity vs A55 disk build (psi = 0, pi/2)
san = []
for p in (0.0, math.pi / 2, 1.0471):
    G, lk = Lpsi(ZC, p); Gd = C25.Gp(p); dlt = G - Gd; san.append(dict(psi=p, op_diff=opn(dlt), max_abs_diff=float(np.abs(dlt).max()), disk_op=opn(Gd), K_leak=lk)); del G, Gd, dlt
log('SANITY', json.dumps(san))
json.dump(dict(coefL=coefL, fro=fro.tolist(), herm2=herm2.tolist(), sanity=san, MZ1=MZ1, R=R, r=r, N=N, NL=NL), open(OUT + '/stage3.json', 'w'))
# ---------- assemble certified bounds ----------
rho = r / R; alias = lambda k: MR / R ** k * rho ** N / (1 - rho ** N)
def ff(nn, k): return math.factorial(nn) // math.factorial(nn - k)
def E(nn): return coefL[nn]['sup_psi'] + coefL[nn]['herm_term'] if nn < NL else WN2 * fro[nn]
def S(k, d):
    ex = sum(ff(nn, k) * (d ** (nn - k) if nn > k else 1.0) * (E(nn) / r ** nn + alias(nn)) for nn in range(k, N))
    x = d / R; tail = sum(ff(nn, k) * x ** (nn - k) * MR / R ** k for nn in range(N, 3000)) if d > 0 else 0.0
    exact_only = sum(ff(nn, k) * (d ** (nn - k) if nn > k else 1.0) * E(nn) / r ** nn for nn in range(k, min(NL, N)))
    return dict(total=ex + tail, exact_part=exact_only, frob_part=sum(ff(nn, k) * (d ** (nn - k) if nn > k else 1.0) * E(nn) / r ** nn for nn in range(max(k, NL), N)),
                alias_part=sum(ff(nn, k) * (d ** (nn - k) if nn > k else 1.0) * alias(nn) for nn in range(k, N)), tail=tail)
DL = [0.0, 0.0025, 0.005, 0.01, 0.02, 0.03, 0.04, 0.05, 0.06]
bounds = {str(k): {str(d): S(k, d) for d in DL if d < R} for k in (1, 2, 3, 4)}
# crude 2D l_inf polydisc bound for the mixed-derivative Cauchy estimate
R2 = 0.9 * Rloc2; MZ2 = Mz(D2op, D2F, R2)
log('MZ2', json.dumps(MZ2))
out = dict(tag=tag, label='rigorous* (float)', U1='U(1)-false', t_star=[T0, T1], dir=list(UD), SMAX=SM, param='t(z) = t* + z*(u0,u1); d/dz = u0 d0 + u1 d1', N=N, NL=NL, r=r, R=R, rho=rho, Rloc_dir=Rloc1, Rloc_e0_compat_key=Rloc1, Rloc_2D_linf=Rloc2,
           l0=l0, l1=l1, g00=g, MZ_1D=MZ1, M_R=MR, R2=R2, MZ_2D=MZ2, fro=fro.tolist(), herm_fro=np.sqrt(herm2).tolist(), coefL=coefL, perron_max_dist=max(p['dist_l0'] for p in perron),
           perron_max_res=max(max(p['res_right'], p['res_left']) for p in perron), sanity=san, bounds=bounds, b00=b00, b00_size=sizes[b00],
           center_herm_err=max(c['herm_err'] for c in cen))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(HERE, f'a68_cauchy_{tag}.json'), 'w'), indent=1)
for f in os.listdir(OUT):
    if f.endswith('.bin'): os.remove(os.path.join(OUT, f))
log('DONE', json.dumps({k: {d: v['total'] for d, v in bounds[k].items()} for k in bounds}))
