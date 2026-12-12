"""A74 (a74_cauchy2d_fast.py) = A71 a71_cauchy2d.py with the A74 point-grouped fast path (same math, same bound):
  blocks with NQ m^2 16 <= 2e8 B: stack in RAM, trig sum for a group of points as two BLAS products E_+ @ B_flat, conj(1/E) @ B_flat (T = B0 + U + V^dagger);
  larger blocks (m >= 586, incl. b00 m=1468): point-grouped streaming -- B_q^dagger written once (contiguous) to BH.tmp; per group of G = floor(1.5e8/(16 m^2)) points,
  each B_q / B_q^dagger file is read ONCE in column chunks and T_flat[group, cols] = [1, e_q, 1/e_q] @ [B0; B_q; B_q^dagger][:, cols] (one zgemm, K = 85).  Everything downstream (Perron, T^7, P.tmp, chunked fft2,
  L_psi, bound) is the A71 code.  FR extended by 0.925, 0.95.  Env A74_BENCH=b1,b2: benchmark mode (old A71 point loop vs fast path on those non-b00 blocks,
  Z = -T^7/l0^7, chunked-fft2 comparison of all N0 x N1 coefficients), writes a74_bench.json and exits.
Original A71 docstring: A71 Goal 2: interior 2D polydisc Cauchy-FFT (A49 theorem, 2D) for G'_poly(t, psi) = L_psi[Z(t)] at p_c, Z = (1+c) P - T^7/lambda^7 (blockwise).
T(p_c + z) = sum_q A_q e^{i q.(p_c+z)} (A61 85 harmonics via A56 D4 images, a62_common); stored half set B_q = A_q e^{i q.p_c} (q0>0 or q0=0<q1) + B_0,
T(p_c+z) = B_0 + sum_{q in H} (B_q e^{i q.z} + B_q^dagger e^{-i q.z})   [uses A_{-q} = A_q^dagger; checked per block against the FULL 85-term sum].
Polydisc DFT: z_jk = (r0 w0^j, r1 w1^k), N0 x N1 grid; conjugate pairing Z(p_c + conj z) = Z(p_c + z)^dagger (PREFLIGHT 1, checked at T level for every block,
at Z level incl. the Perron projector for b00) -> only N0 N1/2 + #selfconj/2 points solved.  Zhat_ab = DFT = c_ab r0^a r1^b + alias.
Bound (real |x0|,|x1| <= d):  sup ||d0^2 G'_poly(p_c+x)|| <= sum_{a>=2,a<N0,b<N1} a(a-1) d^(a-2+b) [E_ab/(r0^a r1^b) + M_R R^-(a+b) kappa] + M_R/R^2 sum_{a>=N0 or b>=N1, a>=2} a(a-1) x^(a-2+b),
E_ab = sup_psi ||L_psi Zhat_ab|| (exact, psi-Fourier degree 4) + herm term for a>=2, a+b<=NEX, else ||W||^2 ||Zhat_ab||_F;  kappa = 1/((1-rho0^N0)(1-rho1^N1)) - 1;
M_R = ||W||^2 M_Z(R) crude polydisc bound (D_op(R) = sum_q (e^{|q|_1 R}-1) nu_q, as A68 MZ_2D) recomputed AT p_c; R = f R_loc_2D(p_c), best of f in FR.
Also: U_X L(Zhat_ab) U_X^T vs L(Zhat_ba) (direct check of the d1^2 = d0^2 reduction on the actual coefficients, r0 = r1).
usage: a71_cauchy2d.py tag t0 t1 N0 N1 r0 r1 KPDIR BTAG d NEX.  rigorous* (float), U(1)-false (caveats: A64 ||W||^2 = 4.1114)."""
import sys, os, gc, math, json, time
tag, T0, T1, N0, N1, r0, r1, KP, BT, DD, NEX = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7]), sys.argv[8], sys.argv[9], float(sys.argv[10]), int(sys.argv[11])
os.environ['DATA25'] = KP; os.environ['BTAG'] = BT
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
import common25 as C25
n = C25.n; dq = 14; C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time()
OUT = '/tmp/ym35/a74/' + tag; BENCH = [int(x) for x in os.environ.get('A74_BENCH', '').split(',') if x]; os.makedirs(OUT, exist_ok=True)
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nb = len(keys); b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0']); kh = BL.kh
A4s = []
for b in range(nb):
    I = BL.BLK[keys[b]]; A4 = np.array(np.unravel_index(I, (dq,) * 4)); rest = [a for a in range(4) if a != S0]
    A4s.append((np.ravel_multi_index(A4[rest], (dq,) * 3), A4[S0], kh[I]))
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
QL = [tuple(q) for q, r_, gi_ in harm_list(0)]; QH = sorted(q for q in QL if q[0] > 0 or (q[0] == 0 and q[1] > 0))
assert (0, 0) in QL and len(QL) == 2 * len(QH) + 1 and set(QL) == set((-q[0], -q[1]) for q in QL)
qslot = {(0, 0): 0}; qslot.update({q: i + 1 for i, q in enumerate(QH)}); NQ = len(QH) + 1
for b in range(nb): assert sorted(tuple(q) for q, r_, gi_ in harm_list(b)) == sorted(QL)
J = [(j, k) for j in range(N0) for k in range(N1)]; partner = lambda j, k: ((-j) % N0, (-k) % N1)
reps = [p for p in J if p <= partner(*p)]; NP = len(reps)
def zt(j, k): return (r0 * np.exp(2j * np.pi * j / N0), r1 * np.exp(2j * np.pi * k / N1))
ZT = (0.007 + 0.004j, -0.005 + 0.006j); ZTc = (ZT[0].conjugate(), ZT[1].conjugate())
EXS = [(a, b) for a in range(2, N0) for b in range(N1) if a + b <= NEX]; SYMP = [((2, 0), (0, 2)), ((2, 1), (1, 2))]
FOK = EXS + [p[1] for p in SYMP]
FO = {k: open(f'{OUT}/Z_{k[0]}_{k[1]}.bin', 'w+b') for k in FOK}
for f in FO.values(): f.truncate(tot * 16)
ZCF = open(OUT + '/Zc.bin', 'w+b'); ZCF.truncate(tot * 16)
log('grid', N0, N1, 'r', r0, r1, 'distinct points', NP, 'of', N0 * N1, 'NQ', NQ, 'EXS', EXS)
fro2 = np.zeros((N0, N1)); herm2 = {k: 0.0 for k in FOK}; c00err2 = 0.0; zc2 = 0.0
pre = dict(T_conj_relmax=0.0, T_half_vs_full_relmax=0.0, B0_herm=0.0, center_herm=0.0, selfconj_point_herm=0.0, worst_block=None)
cen = [None] * nb; nu2d = [None] * nb; perron = []; lamd = {}
def D2op(b, R): return sum(math.expm1(k * R) * a for k, a, f in nu2d[b])
def D2F(b, R): return sum(math.expm1(k * R) * f for k, a, f in nu2d[b])
def bis(f, lo=0.0, hi=3.0):
    for _ in range(80):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
def T7(T): X = T @ T; X = X @ T; X = X @ X; return X @ T
def perron_at(T, v, u, sig, m):
    for it in range(15):
        lu = sl.lu_factor(T - sig * np.eye(m), check_finite=False)
        v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
        lm = (u @ (T @ v)) / (u @ v); rr = float(np.linalg.norm(T @ v - lm * v)); rl = float(np.linalg.norm(u @ T - lm * u)); sig = lm
        if rr < 1e-13 * abs(lm) and rl < 1e-13 * abs(lm): break
    return lm, np.outer(v, u) / (u @ v), v, u, rr, rl, it + 1
ZP = [zt(j, k) for (j, k) in reps]
EP = np.array([[np.exp(1j * (q[0] * z0 + q[1] * z1)) for q in QH] for (z0, z1) in ZP]); EMC = np.conj(1.0 / EP); btime = []; BL0 = 2.971113825369788
def gen_T(m, inram, Bget, BM_):
    """yields ((j,k), T(p_c + z_jk)) for all reps in order; T = B0 + sum_q (e_q B_q + e_q^-1 B_q^dagger)."""
    if inram:
        Bst = BM_[1:].reshape(NQ - 1, m * m); G = max(1, int(0.8e8 // (16 * m * m)))
        for g0 in range(0, NP, G):
            U = EP[g0:g0 + G] @ Bst; V = EMC[g0:g0 + G] @ Bst
            for ii in range(U.shape[0]): yield reps[g0 + ii], BM_[0] + U[ii].reshape(m, m) + V[ii].reshape(m, m).conj().T
            del U, V
        return
    G = max(1, int(1.5e8 // (16 * m * m))); BHF = open(OUT + '/BH.tmp', 'w+b'); BHF.truncate((NQ - 1) * m * m * 16); M2 = m * m; K2 = 2 * NQ - 1
    for i in range(NQ - 1): BHF.seek(i * M2 * 16); BHF.write(np.ascontiguousarray(Bget(i + 1).conj().T).tobytes())
    BHF.flush(); cc = max(1024, int(4e7 // (16 * K2))); Sbuf = np.empty((K2, cc), complex)
    def rd(fh, s, c0, c1): fh.seek((s * M2 + c0) * 16); return np.frombuffer(fh.read((c1 - c0) * 16), complex)
    for g0 in range(0, NP, G):
        gs = min(G, NP - g0); Eg = np.concatenate([np.ones((gs, 1), complex), EP[g0:g0 + gs], 1.0 / EP[g0:g0 + gs]], axis=1); Tg = np.empty((gs, M2), complex)
        for c0 in range(0, M2, cc):
            c1 = min(M2, c0 + cc); w = c1 - c0; S_ = Sbuf[:, :w]
            S_[0] = rd(BF, 0, c0, c1)
            for i in range(NQ - 1): S_[1 + i] = rd(BF, i + 1, c0, c1); S_[NQ + i] = rd(BHF, i, c0, c1)
            Tg[:, c0:c1] = Eg @ S_
        for ii in range(gs): yield reps[g0 + ii], Tg[ii].reshape(m, m)
        del Tg
    BHF.close(); os.remove(OUT + '/BH.tmp')
BRES = []
def bench(b, m, inram, Bget, BM_, l0b):
    rec = dict(b=b, m=m, inram=inram, grid=[N0, N1], points=NP)
    def Tz_old(z0, z1):
        X = Bget(0).copy()
        for q in QH:
            Y = Bget(qslot[q]); e = np.exp(1j * (q[0] * z0 + q[1] * z1)); X += Y * e; X += Y.conj().T * (1.0 / e); del Y
        return X
    def run(path, gen):
        f = open(path, 'w+b'); f.truncate(N0 * N1 * m * m * 16); t = time.time()
        for (j, k), T in gen:
            Zm = T7(T) / (-l0b ** 7); f.seek((j * N1 + k) * m * m * 16); f.write(np.ascontiguousarray(Zm).tobytes()); pj = partner(j, k)
            if pj != (j, k): f.seek((pj[0] * N1 + pj[1]) * m * m * 16); f.write(np.ascontiguousarray(Zm.conj().T).tobytes())
            del Zm
        f.flush(); return f, time.time() - t
    fo, to = run(OUT + '/Pold.tmp', (((j, k), Tz_old(*zt(j, k))) for (j, k) in reps)); rec['old_points_s'] = round(to, 2); log('BENCH old', b, m, to)
    fn, tn = run(OUT + '/Pnew.tmp', gen_T(m, inram, Bget, BM_)); rec['new_points_s'] = round(tn, 2); log('BENCH new', b, m, tn)
    ch = max(1, int(4e7 / (16 * m * N0 * N1))); mx = 0.0; sc = 0.0; tf = 0.0; crel = np.zeros((N0, N1)); cn = np.zeros((N0, N1))
    for i0 in range(0, m, ch):
        i1 = min(m, i0 + ch); c_ = i1 - i0; Ys = []
        for f in (fo, fn):
            arr = np.empty((N0, N1, c_, m), complex)
            for (j, k) in J: f.seek(((j * N1 + k) * m * m + i0 * m) * 16); arr[j, k] = np.frombuffer(f.read(c_ * m * 16), complex).reshape(c_, m)
            t = time.time(); Ys.append(np.fft.fft2(arr, axes=(0, 1)) / (N0 * N1)); tf += time.time() - t; del arr
        Dm = np.abs(Ys[1] - Ys[0]); mx = max(mx, float(Dm.max())); sc = max(sc, float(np.abs(Ys[0][0, 0]).max()))
        crel += (np.abs(Ys[1] - Ys[0]) ** 2).sum(axis=(2, 3)); cn += (np.abs(Ys[0]) ** 2).sum(axis=(2, 3)); del Ys, Dm
    fo.close(); fn.close(); os.remove(OUT + '/Pold.tmp'); os.remove(OUT + '/Pnew.tmp')
    rec.update(max_absdiff_over_max_Zhat00=mx / sc, max_Zhat00=sc, fft_s_each=round(tf / 2, 2), speedup_points=round(to / tn, 2),
               coef_reldiff_F={f'{a},{c}': float(np.sqrt(crel[a, c] / max(cn[a, c], 1e-300))) for a in range(5) for c in range(3) if a + c <= 4}, rss_MiB=rss(), memav_MiB=memav())
    BRES.append(rec); log('BENCH', json.dumps(rec))
order = ([b00] + [b for b in range(nb) if b != b00]) if not BENCH else BENCH
if BENCH: l0 = BL0
for bi, b in enumerate(order):
    m = sizes[b]; INRAM = NQ * m * m * 16 <= 2.0e8; written = set(); BM_ = None; tb0 = time.time()
    if INRAM:
        BM_ = np.zeros((NQ, m, m), complex)
        def Bget(s): return BM_[s]
        def Bput(s, X): BM_[s] = X
    else:
        BF = open(OUT + '/B.tmp', 'w+b'); BF.truncate(NQ * m * m * 16)
        def Bget(s): BF.seek(s * m * m * 16); return np.frombuffer(BF.read(m * m * 16), complex).reshape(m, m)
        def Bput(s, X): BF.seek(s * m * m * 16); BF.write(np.ascontiguousarray(X, dtype=complex).tobytes())
    Tf = np.zeros((m, m), complex); Tfc = np.zeros((m, m), complex); h2 = []
    for q, r, gi in harm_list(b):
        q = tuple(q); A = image(gi, r, b); ph = np.exp(1j * (q[0] * T0 + q[1] * T1))
        Tf += A * (ph * np.exp(1j * (q[0] * ZT[0] + q[1] * ZT[1]))); Tfc += A * (ph * np.exp(1j * (q[0] * ZTc[0] + q[1] * ZTc[1])))
        if q in qslot:
            s = qslot[q]; X = A * ph
            if s in written: X = X + Bget(s)
            Bput(s, X); written.add(s); del X
        if q != (0, 0):
            src_ = BM[gi][b][0]
            a_op = op00rep[REPS[r]] if (b == b00 and src_ == b00) else min(float(np.linalg.norm(A)), float(np.sqrt(np.abs(A).sum(0).max() * np.abs(A).sum(1).max())))
            h2.append((abs(q[0]) + abs(q[1]), a_op, float(np.linalg.norm(A))))
        del A
    assert len(written) == NQ; nu2d[b] = h2
    if not INRAM: BF.flush()
    def Tz(z0, z1):
        X = Bget(0).copy()
        for q in QH:
            Y = Bget(qslot[q]); e = np.exp(1j * (q[0] * z0 + q[1] * z1)); X += Y * e; X += Y.conj().T * (1.0 / e); del Y
        return X
    sc = float(np.abs(Tf).max()); Th = Tz(*ZT)
    ce = float(np.abs(Tfc - Tf.conj().T).max()) / sc; he = float(np.abs(Th - Tf).max()) / sc; del Th
    if ce > pre['T_conj_relmax']: pre['T_conj_relmax'] = ce; pre['worst_block'] = b
    pre['T_half_vs_full_relmax'] = max(pre['T_half_vs_full_relmax'], he)
    assert ce < 1e-11 and he < 1e-11, ('PREFLIGHT1 FAIL', b, ce, he)
    B0 = Bget(0); pre['B0_herm'] = max(pre['B0_herm'], float(np.abs(B0 - B0.conj().T).max())); del B0
    T = Tz(0.0, 0.0); pre['center_herm'] = max(pre['center_herm'], float(np.abs(T - T.conj().T).max())); T = 0.5 * (T + T.conj().T)
    if b == b00: w, V = np.linalg.eigh(T); v0 = V[:, -1].copy(); del V
    else: w = np.linalg.eigvalsh(T)
    cen[b] = dict(b=b, m=m, op=float(np.abs(w).max()), F7=float(np.sqrt(np.sum(np.abs(w) ** 14))), l0=float(w[-1]), l1=float(w[-2]) if m > 1 else -1e9)
    if b == b00:
        l0, l1 = cen[b]['l0'], cen[b]['l1']; g = l0 - l1; Rloc2 = bis(lambda R: 2 * D2op(b00, R) < g); D00r = D2op(b00, max(r0, r1)); assert D00r < g / 2
        log('CENTER l0', l0, 'l1', l1, 'g00', g, 'Rloc2D(p_c)', Rloc2, 'D00(r)', D00r)
    X = T7(T); Zc = -X / l0 ** 7
    if b == b00: Zc = Zc + (1 + C0c) * np.outer(v0, v0.conj())
    ZCF.seek(int(off[b]) * 16); ZCF.write(np.ascontiguousarray(Zc).tobytes()); zc2 += float(np.linalg.norm(Zc)) ** 2; del X, Zc, T
    if b == b00:      # PREFLIGHT 1 at the Z level (Perron projector included)
        Ta = Tz(*ZT); Tb = Tz(*ZTc)
        la, Pa, *_ = perron_at(Ta, v0.astype(complex), v0.conj().astype(complex), l0, m); lb, Pb_, *_ = perron_at(Tb, v0.astype(complex), v0.conj().astype(complex), l0, m)
        Za = (1 + C0c) * Pa - T7(Ta) / la ** 7; Zb = (1 + C0c) * Pb_ - T7(Tb) / lb ** 7
        pre['Z_b00_conj_relmax'] = float(np.abs(Zb - Za.conj().T).max() / np.abs(Za).max()); pre['lam_conj_absdiff'] = float(abs(lb - la.conjugate()))
        pre['lam_test'] = [la.real, la.imag]; del Ta, Tb, Pa, Pb_, Za, Zb
        log('PREFLIGHT1', json.dumps(pre))
    if BENCH:
        bench(b, m, INRAM, Bget, BM_, l0 if b == b00 else BL0)
        if not INRAM: BF.close(); os.remove(OUT + '/B.tmp')
        continue
    tpt = time.time(); fp = open(OUT + '/P.tmp', 'w+b'); fp.truncate(N0 * N1 * m * m * 16)
    def put(j, k, Zm): fp.seek((j * N1 + k) * m * m * 16); fp.write(np.ascontiguousarray(Zm).tobytes())
    if b == b00: v = v0.astype(complex); u = v.conj().copy(); sig = l0
    for (j, k), T in gen_T(m, INRAM, Bget, BM_):
        X = T7(T)
        if b == b00:
            lm, P, v, u, rr, rl, it = perron_at(T, v, u, sig, m); sig = lm; lamd[(j, k)] = lm
            perron.append(dict(jk=[j, k], lam=[lm.real, lm.imag], res_right=rr, res_left=rl, dist_l0=float(abs(lm - l0)), P2_minus_P=float(np.abs(P @ P - P).max()), iters=it))
            Zm = (1 + C0c) * P - X / lm ** 7; del P
        else: Zm = X / (-lamd[(j, k)] ** 7)
        put(j, k, Zm); pj = partner(j, k)
        if pj != (j, k): put(*pj, Zm.conj().T)
        else: pre['selfconj_point_herm'] = max(pre['selfconj_point_herm'], float(np.abs(Zm - Zm.conj().T).max()))
        del T, X, Zm
    fp.flush(); tpt = time.time() - tpt
    if not INRAM: BF.close(); os.remove(OUT + '/B.tmp')
    if b == b00:
        assert max(p['dist_l0'] for p in perron) <= D00r * (1 + 1e-9) + 1e-12
        log('PERRON', json.dumps(perron[0]), json.dumps(max(perron, key=lambda p: p['dist_l0'])))
    ch = max(1, int(8e7 / (16 * m * N0 * N1)))
    for i0 in range(0, m, ch):
        i1 = min(m, i0 + ch); c_ = i1 - i0; arr = np.empty((N0, N1, c_, m), complex)
        for (j, k) in J:
            fp.seek(((j * N1 + k) * m * m + i0 * m) * 16); arr[j, k] = np.frombuffer(fp.read(c_ * m * 16), complex).reshape(c_, m)
        Y = np.fft.fft2(arr, axes=(0, 1)); del arr; Y /= (N0 * N1)
        for a in range(N0):
            for bb in range(N1): fro2[a, bb] += np.vdot(Y[a, bb], Y[a, bb]).real
        for kk in FOK: FO[kk].seek((int(off[b]) + i0 * m) * 16); FO[kk].write(np.ascontiguousarray(Y[kk]).tobytes())
        ZCF.seek((int(off[b]) + i0 * m) * 16); zr = np.frombuffer(ZCF.read(c_ * m * 16), complex).reshape(c_, m); c00err2 += float(np.linalg.norm(Y[0, 0] - zr)) ** 2; del Y, zr
    fp.close(); os.remove(OUT + '/P.tmp'); btime.append(dict(b=b, m=m, inram=INRAM, points_s=round(tpt, 2), total_s=round(time.time() - tb0, 2)))
    for kk in FOK:
        FO[kk].flush(); FO[kk].seek(int(off[b]) * 16); Yb = np.frombuffer(FO[kk].read(m * m * 16), complex).reshape(m, m); herm2[kk] += float(np.linalg.norm(Yb - Yb.conj().T)) ** 2; del Yb
    if bi % 20 == 0 or m >= 900: log('blk', bi, b, m, json.dumps(btime[-1]))
if BENCH:
    json.dump(dict(label='numeric (float) timing + accuracy', U1='U(1)-false', p_c=[T0, T1], blocks=BRES, maxrss_MiB=rss(), wall_s=time.time() - t00), open(os.path.join(HERE, 'a74_bench.json'), 'w'), indent=1)
    for f in os.listdir(OUT):
        if f.endswith('.bin') or f.endswith('.tmp'): os.remove(os.path.join(OUT, f))
    log('BENCH DONE'); sys.exit(0)
fro = np.sqrt(fro2); log('DFT done; fro row a=0..4 (b=0):', fro[:5, 0].tolist(), 'center check ||Zhat00 - Zc||_F', math.sqrt(c00err2), '||Zc||_F', math.sqrt(zc2))
# ---------- L_psi ----------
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
def supL(F):
    lks = []
    for j, p in enumerate(PS9):
        G, lk = Lpsi(F, p); lks.append(lk); G.tofile(f'{OUT}/G{j}.bin'); del G
    ld = lambda j: np.fromfile(f'{OUT}/G{j}.bin').reshape(n, n)
    C0m = sum(ld(j) for j in range(9)) / 9; tot_ = opn(C0m); parts = [tot_]; del C0m
    pc = 0.4321; Gc, _ = Lpsi(F, pc); Rc = sum(ld(j) * (1 + 2 * sum(math.cos(mm * (pc - PS9[j])) for mm in range(1, 5))) / 9 for j in range(9)); rec = float(np.abs(Gc - Rc).max()); scl = float(np.abs(Gc).max()); del Gc, Rc
    for mm in range(1, 5):
        A = sum(ld(j) * (2 * math.cos(mm * PS9[j]) / 9) for j in range(9)); B = sum(ld(j) * (2 * math.sin(mm * PS9[j]) / 9) for j in range(9))
        P = A @ A; P += B @ B; del A, B; x = math.sqrt(max(lmax(P), 0.0)); del P; parts.append(x); tot_ += x
    gc.collect(); return dict(sup_psi=tot_, parts=parts, K_leak=max(lks), recon_abs=rec, recon_scale=scl)
coefL = {}
for kk in EXS:
    FO[kk].flush(); c = supL(FO[kk]); c['herm_term'] = WN2 * math.sqrt(herm2[kk]) / 2; c['frob_bound'] = WN2 * float(fro[kk]); coefL[kk] = c; log('L', kk, json.dumps(c))
# direct d1^2 = d0^2 reduction check on the actual coefficients: U_X L_psi(Zhat_ab) U_X^T vs L_psi(Zhat_ba)
UX = np.fromfile('/tmp/ym35/a70/UX.bin').reshape(n, n); symchk = []
for (ab, ba) in SYMP:
    FO[ba].flush()
    for p in (math.pi / 2,):
        G1, _ = Lpsi(FO[ab], p); G2, _ = Lpsi(FO[ba], p); X = UX @ G1 @ UX.T
        symchk.append(dict(ab=list(ab), ba=list(ba), psi=p, maxabs_diff=float(np.abs(X - G2).max()), op_diff=opn(X - G2), scale_op=opn(G2))); del G1, G2, X
    log('SYM', json.dumps(symchk[-1]))
del UX
json.dump(dict(coefL={str(k): v for k, v in coefL.items()}, fro=fro.tolist(), pre=pre, symchk=symchk), open(OUT + '/stage3.json', 'w'))
# ---------- assemble ----------
def Mz(R):
    d00 = D2op(b00, R)
    if not d00 < g / 2: return None
    lam_lo = l0 - d00; Pb = (g / 2) / (g / 2 - d00); tot2 = 0.0
    for x in cen:
        dop = D2op(x['b'], R); dF = D2F(x['b'], R); tau = x['op']; F7 = x['F7'] + (dF * ((tau + dop) ** 7 - tau ** 7) / dop if dop > 0 else 0.0)
        zz = F7 / lam_lo ** 7 + ((1 + C0c) * Pb if x['b'] == b00 else 0.0); tot2 += zz * zz
    return dict(M_Z=math.sqrt(tot2), M_R=WN2 * math.sqrt(tot2), D00=d00, lam_lo=lam_lo, Pb=Pb)
def E(a, b): return coefL[(a, b)]['sup_psi'] + coefL[(a, b)]['herm_term'] if (a, b) in coefL else WN2 * float(fro[a, b])
def bound(d, R, MR):
    rho0, rho1 = r0 / R, r1 / R; kap = 1 / ((1 - rho0 ** N0) * (1 - rho1 ** N1)) - 1; x = d / R
    ex = fr = al = 0.0
    for a in range(2, N0):
        for b in range(N1):
            w = a * (a - 1) * (d ** (a - 2 + b) if a - 2 + b > 0 else 1.0)
            t = w * E(a, b) / (r0 ** a * r1 ** b)
            if (a, b) in coefL: ex += t
            else: fr += t
            al += w * MR * R ** -(a + b) * kap
    tl = 0.0
    if d > 0:
        for a in range(2, 400):
            for b in range(0, 400):
                if a >= N0 or b >= N1: tl += a * (a - 1) * x ** (a - 2 + b)
        tl *= MR / R ** 2
    else: tl = 0.0
    return dict(total=ex + fr + al + tl, exact_part=ex, frob_part=fr, alias_part=al, tail=tl, kappa=kap)
FR = [0.5, 0.6, 0.7, 0.8, 0.9, 0.925, 0.95]; cand = []
for f in FR:
    R = f * Rloc2; mz = Mz(R)
    if mz is None or R <= max(r0, r1, DD): continue
    cand.append(dict(f=f, R=R, MZ=mz, b=bound(DD, R, mz['M_R'])))
best = min(cand, key=lambda c: c['b']['total']); R = best['R']; MR = best['MZ']['M_R']
bounds = {str(dd): bound(dd, R, MR) for dd in (0.0, 0.0025, 0.005, 0.0075, DD)}
center_terms = {str(k): 2 * E(*k) / (r0 ** k[0] * r1 ** k[1]) for k in [(2, 0)]}
row01 = {f'a{a}': [float(x) for x in fro[a, :6]] for a in (0, 1)}
out = dict(tag=tag, label='rigorous* (float)', U1='U(1)-false', p_c=[T0, T1], N0=N0, N1=N1, r0=r0, r1=r1, d=DD, points_solved=NP, NEX=NEX, EXS=[list(k) for k in EXS],
           l0=l0, l1=l1, g00=g, Rloc_2D_pc=Rloc2, R=R, R_frac=best['f'], MZ_2D=best['MZ'], M_R=MR, candidates=[dict(f=c['f'], R=c['R'], M_R=c['MZ']['M_R'], total=c['b']['total']) for c in cand],
           S_d0sq=bounds[str(DD)]['total'], chord_2D=(2 * DD) ** 2 / 4 * bounds[str(DD)]['total'], bounds=bounds, center_d0sq_main=center_terms,
           a01_rows_frob_note='a = 0, 1 rows are annihilated by d0^2 (contribute 0 to S); their ||Zhat_ab||_F (b<6) for reference', a01_rows_frob=row01,
           coefL={str(k): v for k, v in coefL.items()}, fro=fro.tolist(), herm_fro={str(k): math.sqrt(v) for k, v in herm2.items()}, preflight1=pre, symchk=symchk,
           center_dft_check=dict(Zhat00_minus_Zc_F=math.sqrt(c00err2), Zc_F=math.sqrt(zc2)),
           perron_max_dist=max(p['dist_l0'] for p in perron), perron_D00_r=D00r, perron_max_res=max(max(p['res_right'], p['res_left']) for p in perron), perron_max_iters=max(p['iters'] for p in perron), block_times=btime)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(HERE, f'a74_cauchy2d_{tag}.json'), 'w'), indent=1)
for f in os.listdir(OUT):
    if f.endswith('.bin'): os.remove(os.path.join(OUT, f))
log('DONE S', out['S_d0sq'], 'chord_2D', out['chord_2D'], json.dumps(bounds[str(DD)]))
