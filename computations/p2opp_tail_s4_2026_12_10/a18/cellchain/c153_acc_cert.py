# PORTED by cellchain/port.py from ../a153_acc_cert.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A153 (a153_acc_cert.py): rigorous (verified binary64 + arb) bound on the error of /tmp/ym35/a130/acc.bin (convention C-acc).  U(1)-false.
Object.  X_k^ex(psi) = exact 2D torus DFT (exact nodes z_p = t* + R e^{2 pi i m/N}, exact weights f/N^2 cos/sin(2 pi k.m/N), exact 9-point psi-DFT at exact psi_r = 2 pi r/9)
of the exact G'_poly(z_p, psi) node values (a122/a129 definition, stored T_k, Q, W, Pi1, kh exact; T_0 -> Hermitian part, ah carried), in the parity basis Q W.
Claim.  On the closed polydisk |u_j| <= R and for all psi:  ||sum_k (acc_k - X_k^ex)(psi)(u/R)^k||_F <= delta_acc, with
  delta_acc = sqrt(2 sum_p eps_p^2) sqrt(lam_max(G) |KL|) + fold,   eps_p = ePsiF_p + Lambda_9 erm_p + modeR_p  (per node, sup over psi),
  G = Cc^T Cc + Cs^T Cs (exact weights; Gershgorin in arb), Lambda_9 = rigorous Lebesgue constant of the 9-point psi interpolation (grid + Lipschitz 20),
  i.e. Delta(u) = sum_p [Re e_p Lc_p(u) + Im e_p Ls_p(u)] (interpolation form of the DFT error) bounded by Cauchy-Schwarz; fold = sum_k sqrt2 (gamma_344 S_k + |weight rad|_k) sum_i ||mode_i||_F
  (9-point Parseval: sum_i ||mode_i||_F <= 3 sqrt2 max_r ||G_r||_F).  Propagation (H-trick, A151 plan): e_B += 2 FAC150 delta_acc in the A146/A150/A151 surplus (all three blocks).
Method.  The a130 float pipeline is re-executed bitwise (same pass1 chunks, same code order, 1 thread) to obtain ITS intermediate floats (T~, LAPACK eigenvectors, P0~, T7~, F~);
bitwise identity is checked per node on the six Perron diagnostics a130 recorded (lam0 re/im, gap, max|other|, residual, idempotency, commutator) and, in the self-test, on the
nine psi-mode Frobenius norms.  Error bounds (each proved):
  (a) pass1 Fourier sum: ||A~_p - sum_q e^{ik_q.z_p} X_q||_F <= sum_q (cdot(43)|w~_q| + |w~_q - w_q|) ||X_q||_F (w~ the float phases, |w~ - w| in arb); T~ = A~_p + A~_cj^H - X_0^H
      plus two additions (u), plus ah (Hermitian-part convention).
      Residuals r use the componentwise bound cdot(m) || |A||x~| ||.  (eps_node in the node records keeps the superseded factor 17; combine recomputes with Lambda_9.)
  (b) Perron eigenpair of the EXACT T(z_p): bordered-matrix lemma.  B = [[T - lam~ I, -x~], [u~^H, 0]]; if sigma_min(B) >= s and r = ||(T - lam~) x~|| with 4 r / s^2 <= 1,
      the map (d, mu) -> B^{-1}(-r + mu d; 0) has a fixed point with ||(d, mu)|| <= 2 r / s, i.e. an exact eigenpair x = x~ + d, lam = lam~ + mu (u~^H d = 0).  Same for the left
      eigenvector y = u~ + e (x~^H e = 0) with B' = [[T^H - conj(lam~) I, -u~], [x~^H, 0]].  Both eigenvalues lie within 1e-11 of lam~ and A123/A147 isolation (unique eigenvalue with
      Re > 0.9805 on the box) makes them the same simple Perron eigenvalue, so P0 = x y^H / (y^H x) with y^H x = u~^H x~ + e^H d.  sigma_min(B~) by verified Cholesky of B^H B.
  (c) T^7 chain (T2, T4, T6, T7 as a130) with propagated rounding and 7 max^6 ||T - T~||;  ||T~||_2 by nb_ub (Gram + Cholesky for the Perron block).
  (d) complex division X / y (numpy: Smith's algorithm with scalar rat, scl): fl(X/y) = X c~ + E, c~ = scl (1 - i rat) or scl (rat - i), ||E||_F <= sqrt2 gamma_3 (1 + |rat|)|scl| ||X||_F;
      |c~ - 1/y_exact| in acb (y_exact = lam^7 as an acb ball, or u~^H x~).  Outer product sqrt2 gamma_2, scalar products u.
  (e) psi-uniform part: Phi(S(psi) (F~ - F) S(psi)^*) is an exact degree-4 trig polynomial, sup_psi <= ||QW||^2 ||Pi1||^3 S2 ||F~ - F||_F; its 9-sample DFT is exact.
  (f) per-sample rounding (feature rounding vs arb features at exact psi_r, sparse products, block accumulation, tau, PV, fl(Q W) vs Q W, two-sided products, symmetrisation),
      a-priori from the certified norms (real dgemm gamma_n; fl(Q W) vs Q W a posteriori by error-free Ozaki slicing); propagated with Lambda_9 plus the CW rounding; fold (<= 14 chunked dot products of
      length 25 per entry) and float weights f/N^2 cos/sin.
Stages: smith (self-test of the division model) | prep | chunk CI | run | combine.  Scratch /tmp/ym35/a153 (A/ pass1 files deleted after each chunk)."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource, subprocess, gc
import cellcfg as K; HERE = K.A18; H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H)
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE)
from a147_vf import fro_ub, nb_ub, herm_op_ub, herm_sym, lam_min_lb, matvec, gamA, cdot, up, lo, U, SAFE
from flint import arb, acb, ctx
ctx.prec = 106
AD = f'{K.AD}'; SC = f'{K.sd("a153")}'; os.makedirs(SC + '/A', exist_ok=True); t00 = time.time()
PI = math.pi; d = 14; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444; NN = K.NN; R = K.R; TS = K.TS
PSI = [2 * PI * r / 9 for r in range(9)]; MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']
def cw_row(nm):
    if nm == 'A0': return [1 / 9] * 9
    m = int(nm[-1]); f = math.cos if nm.startswith('cos') else math.sin; return [2 / 9 * f(m * q) for q in PSI]
CW = np.array([cw_row(nm) for nm in MO])
def cj(p): m0, m1 = divmod(p, NN); return ((-m0) % NN) * NN + (-m1) % NN
CAN = [p for p in range(NN * NN) if p <= cj(p)]; assert len(CAN) == 164
st = json.load(open(f'{AD}/state.json')); KL = [tuple(k) for k in st['klist']]
POINTS = {}
for p in range(NN * NN):
    m0, m1 = divmod(p, NN); POINTS[p] = (TS[0] + R * np.exp(2j * PI * m0 / NN), TS[1] + R * np.exp(2j * PI * m1 / NN))
half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_')); assert len(half) == 43 and (0, 0) in half
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]).astype(np.int64); b0 = keys.index((0, 0))
def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), 'MiB', flush=True)
def jl(fn): return [json.loads(l) for l in open(f'{SC}/{fn}')] if os.path.exists(f'{SC}/{fn}') else []
A_ = arb
def g(k): return gamA(k)
# ---------------------------------------------------------------- Smith division model
def smith(y):
    br, bi = float(y.real), float(y.imag)
    if abs(br) >= abs(bi):
        rat = bi / br; scl = 1.0 / (br + bi * rat); return 1, rat, scl, acb(scl) * acb(1, -rat)
    rat = br / bi; scl = 1.0 / (bi + br * rat); return 2, rat, scl, acb(scl) * acb(rat, -1)
def smith_emul(X, y):
    case, rat, scl, _ = smith(y); ar, ai = X.real, X.imag
    if case == 1: return ((ar + ai * rat) * scl) + 1j * ((ai - ar * rat) * scl)
    return ((ar * rat + ai) * scl) + 1j * ((ai * rat - ar) * scl)
def div_bound(fX, y, yex):
    """||fl(X/y) - X/yex||_F <= sqrt2 g3 (1 + |rat|)|scl| ||X||_F + ||X||_F |c~ - 1/yex|  (fX >= ||X||_F)."""
    case, rat, scl, ct = smith(y)
    return up(arb(2).sqrt() * g(3) * (1 + abs(arb(rat))) * abs(arb(scl)) * arb(fX) * (1 + arb(U)) + arb(fX) * abs(ct - 1 / yex)), up(abs(ct))
def stage_smith():
    rg = np.random.default_rng(153); out = {}
    for y in (complex(55.3, 0.7), complex(0.2, -3.1), complex(1.7383515288551994, -2.6e-17) ** 7, complex(-0.5, 0.49)):
        X = rg.normal(size=(300, 300)) + 1j * rg.normal(size=(300, 300)); Z = X / np.complex128(y); E = smith_emul(X, y)
        out[str(y)] = dict(bitwise_equal=bool(np.array_equal(Z, E)), max_ulps=float(np.max(np.abs(Z - E) / np.maximum(np.abs(Z), 1e-300))) / 2 ** -52)
        X1 = rg.normal(size=1000) + 1j * rg.normal(size=1000); out[str(y) + '_1d'] = bool(np.array_equal(X1 / np.complex128(y), smith_emul(X1, y)))
    json.dump(out, open(f'{SC}/smith.json', 'w'), indent=1); log('smith', json.dumps(out))
# ---------------------------------------------------------------- exact features
def ph_exact_psi(psi):
    q = [psi.sin(), arb(0), psi.cos(), arb(0)]
    Um = [[acb(q[0], q[1]), acb(-q[2], q[3])], [acb(q[2], q[3]), acb(q[0], -q[1])]]
    D1 = [[Um[1][1], Um[1][0]], [Um[0][1], Um[0][0]]]   # calibration 'P'
    s2 = arb(2).sqrt(); iso = [[arb(1), arb(0), arb(0)], [arb(0), 1 / s2, arb(0)], [arb(0), 1 / s2, arb(0)], [arb(0), arb(0), arb(1)]]
    K = [[D1[i // 2][jj // 2] * D1[i % 2][jj % 2] for jj in range(4)] for i in range(4)]
    D2 = [[sum((iso[i][p] * K[i][jj] * iso[jj][qq] for i in range(4) for jj in range(4)), acb(0)) for qq in range(3)] for p in range(3)]
    return [acb(1)] + [s2 * D1[a][b] for a in range(2) for b in range(2)] + [arb(3).sqrt() * D2[p][qq] for p in range(3) for qq in range(3)]
def zexact(p):
    m0, m1 = divmod(p, NN); pi = arb.pi(); _cx = lambda e: eval(e, {'PI': pi, 'pi': pi}) if isinstance(e, str) else arb(e); t = tuple(_cx(e) for e in K.CFG['centre']); Rx = _cx(K.CFG['delta'])
    return tuple(acb(t[j]) + Rx * acb(0, 2 * pi * m / NN).exp() for j, m in ((0, m0), (1, m1)))
def weights(p):
    """float phases exactly as a130 pass1, exact phases, and |w~ - w| per half-k."""
    zf = POINTS[p]; zx = zexact(p); out = []
    for k in half:
        wf = np.exp(1j * (k[0] * zf[0] + k[1] * zf[1])); wx = (acb(0, 1) * (k[0] * zx[0] + k[1] * zx[1])).exp()
        out.append((up(abs(acb(float(wf.real), float(wf.imag)))), up(abs(acb(float(wf.real), float(wf.imag)) - wx))))
    return out
# ---------------------------------------------------------------- prep (psi/assembly/basis/fold constants, coefficient norms)
def _slices(X, axis, tag, beta=20, ns=3):
    """error-free row/column slicing: X = sum_s S_s + R, S_s integer multiples of 2^(e-beta) with |S_s| <= 2^e (per row/col), saved to scratch."""
    R = X.copy(); fn = []
    for s_ in range(ns):
        mx = np.abs(R).max(axis=axis, keepdims=True); pos = mx > 0
        e = np.where(pos, np.ceil(np.log2(np.where(pos, mx, 1.0))), 0.0).astype(np.int64); e = e + (np.ldexp(1.0, e) < mx)
        sig = 3.0 * np.ldexp(1.0, e + 51 - beta); S = (R + sig) - sig; del sig
        G_ = S / np.ldexp(1.0, e - beta); assert np.all(G_ == np.rint(G_)) and float(np.abs(G_).max()) <= 2.0 ** beta; del G_
        assert np.all(np.abs(S) <= np.ldexp(1.0, e) + 0.0)
        R -= S; f_ = f'{SC}/oz_{tag}{s_}.npy'; np.save(f_, S); fn.append(f_); del S
    return fn, R
def ozaki_dev(Q, W, Qw, dQ_, dW, beta=20):
    """rigorous ||Qw - Q W||_F for the stored float Qw = fl(Q @ W): slice products are exact (|entries| <= 2^beta grid units, n < 2^12, 2 beta + 12 <= 52)."""
    assert n < 2 ** 12 and 2 * beta + 12 <= 52
    fq, RQ = _slices(Q, 1, 'Q', beta); fw, RW = _slices(W, 0, 'W', beta)
    fRQ = fro_ub(RQ); fRW = fro_ub(RW); del RQ, RW
    Dm = Qw.copy(); rnd = arb(0); order = sorted(((i, j) for i in range(3) for j in range(3)), key=lambda t: t[0] + t[1])
    for i, j in order:
        Qi = np.load(fq[i]); Wj = np.load(fw[j]); P = Qi @ Wj; del Qi, Wj
        Dm -= P; del P; rnd += arb(U) * arb(fro_ub(Dm)) * (1 + 2 * arb(U))
    for f_ in fq + fw: os.remove(f_)
    fD = fro_ub(Dm); del Dm
    nQ = (1 + arb(dQ_)).sqrt(); nW = (1 + arb(dW)).sqrt()
    tot = arb(fD) + rnd + arb(fRQ) * nW + (nQ + arb(fRQ)) * arb(fRW)
    return up(tot * SAFE), dict(fro_D=fD, rnd=up(rnd), fro_RQ=fRQ, fro_RW=fRW, dQW=up(tot * SAFE))
def stage_prep():
    from common18 import Data
    out = {}
    FR = {}; AH = {}
    for b, key in enumerate(keys):
        FR[b] = []
        for k in half:
            X = np.fromfile(cf(key, k), dtype=np.complex128).reshape(sizes[b], sizes[b]); FR[b].append(fro_ub(X))
            if k == (0, 0): AH[b] = up(arb(fro_ub(X - X.conj().T)) * (1 + arb(U)) / 2)
            del X
    out['fro'] = FR; out['ah'] = AH; log('prep fro done')
    S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); rem = [a for a in range(4) if a != S0i]; KH2 = arb(0); NZ = {}
    for b, key in enumerate(keys):
        I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); _, inv = np.unique(row, return_inverse=True)
        NZ[b] = int(np.bincount(inv).max()); KH2 += arb(float(np.sum(np.abs(KM.kh[I]) ** 2))) * (1 + arb(len(I)) * arb(U))
    out['KH2'] = up(KH2); out['nz'] = NZ
    dph = []; phmax = []
    for r_ in range(9):
        pf = phis_q(np.array([math.sin(PSI[r_]), 0, math.cos(PSI[r_]), 0]))[0]; px = ph_exact_psi(2 * arb.pi() * r_ / 9)
        dph.append(max(up(abs(acb(complex(pf[a]).real, complex(pf[a]).imag) - px[a])) for a in range(14))); phmax.append(float(np.abs(pf).max()))
    out['dph'] = dph; out['phmax'] = phmax
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = np.array(Z['Pi1']); del Z
    W = np.fromfile(f'{AD}/W.bin').reshape(n, n)
    def odev(X):
        fx = fro_ub(X); G_ = X.T @ X; G_[np.diag_indices(n)] -= 1.0; dv = up(arb(fro_ub(G_)) + (cdot(n) * arb(fx) ** 2 + 2 * arb(U) * (arb(fx) ** 2 + arb(n).sqrt())) * SAFE); return dv
    dQ_ = odev(Q); dW = odev(W); aQ = nb_ub(Q)[2]; aW = nb_ub(W)[2]
    QQ = Q @ W; aQQ = nb_ub(QQ)[2]; dQWo, ozi = ozaki_dev(Q, W, QQ, dQ_, dW); del QQ, Q, W; gc.collect(); log('prep ozaki', json.dumps(ozi))
    pP, _ = herm_op_ub(Pi1.astype(float)); aP = nb_ub(Pi1)[2]
    qw = (1 + arb(dQ_)).sqrt() * (1 + arb(dW)).sqrt()                 # >= ||Q W||_2 (exact product)
    dQWc = cdot(n) * arb(aQ) * arb(aW) * SAFE                         # crude a-priori bound (record only)
    dQW = arb(dQWo)                                                   # >= ||fl(Q W) - Q W||_F (Ozaki error-free slicing, a posteriori)
    out['dQW_crude'] = up(dQWc)
    out.update(devQ=dQ_, devW=dW, aQ=aQ, aW=aW, aQQ=up(arb(aQQ) + dQW), qw=up(qw), dQW=up(dQW), pPi1=pP, aPi1=aP,
               pvfac=up((arb(pP) + cdot(196) * arb(aP) * SAFE) ** 3 - arb(pP) ** 3))
    cwr = 0.0
    for i_, nm in enumerate(MO):
        for r_ in range(9):
            if nm == 'A0': ex = arb(1) / 9
            else:
                m = int(nm[-1]); a_ = 2 * arb.pi() * r_ / 9 * m; ex = 2 * (a_.cos() if nm.startswith('cos') else a_.sin()) / 9
            cwr = max(cwr, up(abs(arb(float(CW[i_, r_])) - ex)))
    out['CW_rad_max'] = cwr; out['CW_abs_sum_max'] = float(max(np.abs(CW).sum(1)))
    wr = {}
    for kk, (k0, k1) in enumerate(KL):
        s_ = arb(0)
        for r_ in range(164):
            p = CAN[r_]; m0, m1 = divmod(p, NN); f = 1.0 if cj(p) == p else 2.0; th = 2 * PI * (k0 * m0 + k1 * m1) / NN
            thx = 2 * arb.pi() * (k0 * m0 + k1 * m1) / NN
            s_ += abs(arb(f / NN ** 2 * math.cos(th)) - f * thx.cos() / NN ** 2) + abs(arb(f / NN ** 2 * math.sin(th)) - f * thx.sin() / NN ** 2)
        wr[str(kk)] = up(s_)
    out['fold_weight_rad'] = wr; out['S2'] = json.load(open(f'{K.sd("a147")}/s2.json'))['S2_sup_ub']
    json.dump(out, open(f'{SC}/prep.json', 'w')); log('prep', json.dumps({k: v for k, v in out.items() if k not in ('fro', 'ah', 'nz', 'fold_weight_rad')}))
# ---------------------------------------------------------------- pass1 exactly as a130
def pass1(pts):
    Ph = np.array([[np.exp(1j * (k[0] * POINTS[p][0] + k[1] * POINTS[p][1])) for k in half] for p in pts])
    fo = [open(f'{SC}/A/A{p}.bin', 'wb') for p in pts]
    for key, m in zip(keys, sizes):
        hh = max(8, int(60e6 / (43 * m * 16)))
        for a0 in range(0, m, hh):
            a1 = min(m, a0 + hh); X = np.empty((43, (a1 - a0) * m), complex)
            for q, k in enumerate(half): X[q] = np.fromfile(cf(key, k), dtype=np.complex128, count=(a1 - a0) * m, offset=a0 * m * 16)
            Y = Ph @ X; del X
            for i, f in enumerate(fo): f.write(Y[i].tobytes())
            del Y
    for f in fo: f.close()
def ldA(i, b): return np.fromfile(f'{SC}/A/A{i}.bin', dtype=np.complex128, count=sizes[b] ** 2, offset=int(off[b]) * 16).reshape(sizes[b], sizes[b])
def T_of(i, b):
    key = keys[b]; T0 = np.fromfile(cf(key, (0, 0)), dtype=np.complex128).reshape(sizes[b], sizes[b])
    T = ldA(i, b); T += ldA(cj(i), b).conj().T; T -= T0.conj().T; return T, T0
def pow7(T, n1, eT):
    m = T.shape[0]; cd = cdot(m); a = arb; N1 = a(n1)
    T2 = T @ T; T4 = T2 @ T2; T6 = T4 @ T2; fT = a(fro_ub(T)); f2 = a(fro_ub(T2)); f4 = a(fro_ub(T4)); del T4
    e2 = cd * fT * fT * SAFE; e4 = e2 * (N1 ** 2 + e2) + N1 ** 2 * e2 + cd * f2 * f2 * SAFE; e6 = e4 * (N1 ** 2 + e2) + N1 ** 4 * e2 + cd * f4 * f2 * SAFE; del T2
    f6 = a(fro_ub(T6)); T7 = T6 @ T; del T6; e7 = e6 * N1 + cd * f6 * fT * SAFE
    return T7, up(e7 + 7 * (N1 + a(eT)) ** 6 * a(eT)), fro_ub(T7)
def Tfourier_err(PR, b, wp, wc, fT0):
    fr = PR['fro'][str(b)]; s_ = arb(0); nA = arb(0); nC = arb(0)
    for q in range(43):
        s_ += (cdot(43) * arb(wp[q][0]) + arb(wp[q][1])) * arb(fr[q]) + (cdot(43) * arb(wc[q][0]) + arb(wc[q][1])) * arb(fr[q])
        nA += arb(wp[q][0]) * arb(fr[q]); nC += arb(wc[q][0]) * arb(fr[q])
    return up((s_ + 2 * arb(U) * (nA + nC + arb(fT0) + 2 * s_) * (1 + arb(U)) + arb(PR['ah'][str(b)])) * SAFE)
def bordered(T, lam, xt, ut, eT, conjT=False):
    """sigma_min lower bound of B_exact = [[A - lam I, -xt], [ut^H, 0]], A = T_exact (or its ^H); residual ||(A - lam) xt||; returns (s, r)."""
    import scipy.linalg as sl
    m = T.shape[0]; Bm = np.zeros((m + 1, m + 1), complex); Bm[:m, :m] = T.conj().T if conjT else T; dg = Bm[np.diag_indices(m)].copy()
    Bm[np.diag_indices(m)] -= lam; Bm[:m, m] = -xt; Bm[m, :m] = ut.conj()
    ediag = up(arb(U) * arb(float(np.linalg.norm(dg - lam))) * (1 + 4 * arb(U)) * SAFE + arb(1e-300))
    Am_ = Bm[:m, :m]; y = Am_ @ xt        # (A~ - lam) x~ with the float diagonal; the true one differs by <= ediag ||x~||
    ab = np.abs(Am_) @ np.abs(xt); del Am_   # componentwise |fl(Ax)-Ax| <= cdot(m) |A||x|; fl(|A||x|) >= (1-gamma_m)(1-4U)|A||x|
    ey = up(cdot(m) * arb(fro_ub(ab)) / ((1 - arb(gamA(m + 4))) * (1 - 8 * arb(U))) * SAFE)
    rr = arb(0)
    for yi in y: rr += arb(float(yi.real)) ** 2 + arb(float(yi.imag)) ** 2
    r_ = up(arb(max(up(rr), 0.0)).sqrt() + arb(ey) + (arb(ediag) + arb(eT)) * arb(fro_ub(xt)))
    fB = fro_ub(Bm); C = Bm.conj().T @ Bm; del Bm; C, exC = herm_sym(C); eC = up((cdot(m + 1) * arb(fB) ** 2 + arb(exC)) * SAFE)
    lf = float(sl.eigvalsh(C, subset_by_index=[0, 0], check_finite=False)[0]); rc = lam_min_lb(C, max(lf, 1e-6), lf=lf); del C
    s2 = arb(rc['lb']) - arb(eC); assert lo(s2) > 0, 'bordered matrix not certified'
    s = lo(arb(lo(s2)).sqrt() - arb(ediag) - arb(eT)); assert s > 0
    return s, r_, dict(lf=lf, s2_lb=lo(s2))
def ainner(a, b_):  # exact a^H b of float vectors (acb)
    s_ = acb(0)
    for x, y in zip(a, b_): s_ += acb(float(x.real), -float(x.imag)) * acb(float(y.real), float(y.imag))
    return s_
def node_cert(r, PR, A130):
    import scipy.linalg as sl
    tn = time.time(); p = CAN[r]; pc = cj(p); wp = weights(p); wc = weights(pc); rec = dict(rank=r, p=p)
    # ---- Perron block, a130 code path
    T, T0 = T_of(p, b0); eT = Tfourier_err(PR, b0, wp, wc, fro_ub(T0)); del T0
    w, vl, vr = sl.eig(T, left=True, right=True); j0 = int(np.argmax(w.real)); lam0 = w[j0]
    oth = np.delete(w, j0); v = vr[:, j0]; u = vl[:, j0]; P0 = np.outer(v, u.conj()) / (u.conj() @ v); del vl, vr
    per = dict(lam0=[lam0.real, lam0.imag], gap_to_rest=float(np.min(np.abs(oth - lam0))), max_abs_other=float(np.max(np.abs(oth))), resid=float(np.linalg.norm(T @ v - lam0 * v)))
    per['proj_idem_err'] = float(np.abs(P0 @ P0 - P0).max()); per['commute_err'] = float(np.abs(T @ P0 - P0 @ T).max())
    ref = A130[r]['perron']; same = all(per[k] == ref[k] for k in ('gap_to_rest', 'max_abs_other', 'resid', 'proj_idem_err', 'commute_err')) and per['lam0'] == ref['lam0']
    rec['bitwise_perron_diagnostics'] = same
    v = np.ascontiguousarray(v); u = np.ascontiguousarray(u); lam = complex(lam0)
    s, rv, iv = bordered(T, lam, v, u, eT); s_, ru, iu = bordered(T, np.conj(lam), u, v, eT, conjT=True)
    assert 4 * rv / s ** 2 <= 1 and 4 * ru / s_ ** 2 <= 1
    rho = up(2 * arb(rv) / arb(s)); rhol = up(2 * arb(ru) / arb(s_)); assert rho < 1e-9 and rhol < 1e-9 and lam.real - rho > 0.9805 + 1e-3
    nv = arb(fro_ub(v)); nu_ = arb(fro_ub(u)); den = ainner(u, v); yx_lo = lo(abs(den) - arb(rho) * arb(rhol)); assert yx_lo > 0
    dP_exact = (arb(rho) * nu_ + nv * arb(rhol) + arb(rho) * arb(rhol)) / arb(yx_lo) + nv * nu_ * arb(rho) * arb(rhol) / (abs(den) * arb(yx_lo))
    denf = u.conj() @ v; dden = cdot(len(v)) * nv * nu_
    ro = arb(2).sqrt() * g(2) * nv * nu_                                        # outer-product rounding (Frobenius)
    db, ct = div_bound(up(nv * nu_ * (1 + g(2) * 2)), denf, den)             # ||fl(O/denf) - O/den||_F
    dP_float = arb(db) + arb(ct) * ro                                         # ||P0~ - x~ u~^H / den||_F
    dP = dP_exact + dP_float; fP = fro_ub(P0)
    s0 = lam0 ** 7; Lb = acb(lam.real, lam.imag) + acb(arb(0, rho), arb(0, rho)); s0x = Lb ** 7
    nbT = herm_op_ub(np.ascontiguousarray(T.conj().T @ T))[0]; n1 = up((arb(nbT) * (1 + 2 * cdot(T.shape[0]) * arb(fro_ub(T)) ** 2 / arb(max(nbT, 1e-300)))).sqrt() * SAFE)
    T7, E7, f7 = pow7(T, n1, eT); del T
    F0 = (c + 1) * P0 - T7 / s0; fF = fro_ub(F0)
    dv, ctT = div_bound(f7, s0, s0x)                                         # fl(T7~/s0~) vs T7~ / s0_exact
    eF0 = (arb(c) + 1) * dP + arb(U) * arb(1.715) * arb(fP) + arb(U) * arb(1.715) * arb(fP) + arb(dv) + abs(1 / s0x) * arb(E7) + arb(U) * (arb(1.715) * arb(fP) + arb(f7) * arb(ctT))
    del T7, P0, F0
    blocks = {str(b0): dict(eT=eT, E7=E7, froF=fF, eF=up(eF0 * SAFE))}
    rec.update(perron=dict(per, s=s, s_left=s_, res_r=rv, res_l=ru, rho=rho, rho_left=rhol, dP_exact=up(dP_exact), dP_float=up(dP_float), n1=n1, eT=eT, E7=E7, inv_s0_ub=up(abs(1 / s0x))))
    for b, key in enumerate(keys):
        if b == b0: continue
        T, T0 = T_of(p, b); eT = Tfourier_err(PR, b, wp, wc, fro_ub(T0)); del T0
        n1 = nb_ub(T)[0]; T7, E7, f7 = pow7(T, n1, eT); del T
        F = -T7 / s0; fF = fro_ub(F); del F
        dv, _ = div_bound(f7, s0, s0x); eF = arb(dv) + abs(1 / s0x) * arb(E7)
        blocks[str(b)] = dict(eT=eT, E7=E7, froF=fF, eF=up(eF * SAFE)); del T7
    # ---- assembly bounds (psi-uniform part + per-sample rounding)
    S2 = arb(PR['S2']); eFtot = sum((arb(x['eF']) ** 2 for x in blocks.values()), arb(0)).sqrt(); fFtot = sum((arb(x['froF']) ** 2 for x in blocks.values()), arb(0)).sqrt()
    Cb = sum((arb(x['froF']) for x in blocks.values()), arb(0)); Rb = sum(((2 * cdot(PR['nz'][b]) + cdot(PR['nz'][b]) ** 2) * arb(blocks[b]['froF']) for b in blocks), arb(0))
    nzmax = max(PR['nz'].values()); qw = arb(PR['qw']); pP = arb(PR['pPi1']); dQW = arb(PR['dQW']); aQQ = arb(PR['aQQ'])
    ePsiF = qw ** 2 * pP ** 3 * S2 * eFtot                                       # sup over psi, exact trig polynomial part
    erl = []
    for r_ in range(9):
        dS = (arb(PR['KH2']) * (1 + 4 * arb(U))).sqrt() * (arb(PR['dph'][r_]) + cdot(1) * arb(PR['phmax'][r_])) * SAFE; S2t = (S2.sqrt() + dS) ** 2
        rS = dS * (S2.sqrt() + S2t.sqrt()) * fFtot; rM = S2t * (Rb + cdot(145) * Cb * (1 + 3 * cdot(nzmax)))
        Mf = S2t * Cb * (1 + 3 * cdot(nzmax)) + rM + arb(tau) / arb(n).sqrt(); rtau = arb(U) * (Mf + arb(tau) / arb(n).sqrt())
        eMr = rS + rM + rtau; ePV = arb(PR['pvfac']) * Mf; Yf = pP ** 3 * Mf + ePV
        qq = qw + dQW; gR = arb(g(n)); e1 = gR * Yf * aQQ; e2 = gR * aQQ * (Yf * qq + e1) + e1 * qq   # real dgemm: gamma_n (any order, FMA ok)
        ebasis = dQW * (qq + qw) * Yf * qq
        eG = 2 * (e1 * 0 + e2) + 2 * ebasis + qw ** 2 * (pP ** 3 * eMr + ePV) * 2
        Gf = qq ** 2 * Yf * 2; eG += 2 * arb(U) * Gf
        erl.append(up(eG * SAFE))
    erm = max(erl); Gnode = up(qw ** 2 * pP ** 3 * (S2 * Cb * 2 + arb(tau) / arb(n).sqrt()) * 2 + arb(erm))
    modeR = up((cdot(9) * arb(PR['CW_abs_sum_max']) + 9 * arb(PR['CW_rad_max'])) * arb(Gnode) * 9)
    eps_node = up((ePsiF + arb(PR['CW_abs_sum_max']) * 0 + 17 * arb(erm) + arb(modeR)) * SAFE)
    rec.update(eF_tot=up(eFtot), froF_tot=up(fFtot), eF_max=max(x['eF'] for x in blocks.values()), eT_max=max(x['eT'] for x in blocks.values()),
               ePsiF=up(ePsiF), e_rnd_sample_max=erm, mode_rnd=modeR, node_fro_ub=Gnode, eps_node=eps_node,
               wall_s=round(time.time() - tn, 1), rss_MiB=rss(), memavail_MiB=mem(), at=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    return rec
def chunk_list(): return [json.loads(l) for l in open(f'{AD}/chunks.jsonl')]
def stage_chunk(ci, only=None):
    PR = json.load(open(f'{SC}/prep.json')); A130 = {x['rank']: x for x in (json.loads(l) for l in open(f'{AD}/nodes.jsonl'))}
    ch = chunk_list()[ci]; ranks = ch['folded'] if only is None else [x for x in ch['folded'] if x in only]
    done = {x['rank'] for x in jl('nodes.jsonl')}; todo = [x for x in ranks if x not in done]
    if not todo: return
    pts = sorted(set(CAN[x] for x in ch['folded']) | set(cj(CAN[x]) for x in ch['folded']))   # a130 pass1 point set of this chunk
    tp = time.time(); pass1(pts); log('pass1', ci, len(pts), round(time.time() - tp, 1))
    for x in todo:
        rec = node_cert(x, PR, A130); rec['chunk'] = ci; open(f'{SC}/nodes.jsonl', 'a').write(json.dumps(rec) + '\n')
        log('node', json.dumps({k: rec[k] for k in ('rank', 'bitwise_perron_diagnostics', 'eps_node', 'ePsiF', 'e_rnd_sample_max', 'eF_tot', 'wall_s')}))
    for f_ in os.listdir(f'{SC}/A'): os.remove(f'{SC}/A/{f_}')
def stage_run():
    me = [sys.executable, '-P', os.path.abspath(__file__)]
    if not os.path.exists(f'{SC}/prep.json') and subprocess.run(me + ['prep']).returncode: return 1
    for ci in range(len(chunk_list())):
        done = {x['rank'] for x in jl('nodes.jsonl')}
        if all(x in done for x in chunk_list()[ci]['folded']): continue
        if subprocess.run(me + ['chunk', str(ci)]).returncode: log('FAILED chunk', ci); return 1
    log('driver done'); return 0
# ---------------------------------------------------------------- combine: Lebesgue constants, fold, propagation through the A151/A150/A146 surplus
def lebesgue9():
    """rigorous Lambda_9 >= sup_psi sum_r |l_r(psi)|, l_r = (1/9)(1 + 2 sum_{m<=4} cos m(psi - psi_r)); period 2pi/9, grid + Lipschitz (<= 20)."""
    M_ = 3000; best = arb(0); h = 2 * arb.pi() / 9 / M_
    for j in range(M_ + 1):
        ps = h * j; s_ = arb(0)
        for r_ in range(9):
            x = ps - 2 * arb.pi() * r_ / 9; s_ += abs(1 + 2 * sum((m * x).cos() for m in range(1, 5))) / 9
        best = max(best, arb(up(s_)))
    return up(best + 20 * h / 2)
def lebesgue2d():
    """sum_p (|Lc_p(w)| + |Ls_p(w)|) eps_p <= sqrt(2 sum_p eps_p^2) sqrt(lam_max(G) |KL|) on the closed polydisk, G = Cc^T Cc + Cs^T Cs (exact weights, arb, Gershgorin)."""
    C = []
    for r_ in range(164):
        p = CAN[r_]; m0, m1 = divmod(p, NN); f = 1 if cj(p) == p else 2; row = []
        for (k0, k1) in KL:
            th = 2 * arb.pi() * (k0 * m0 + k1 * m1) / NN; row.append((f * th.cos() / NN ** 2, f * th.sin() / NN ** 2))
        C.append(row)
    NK = len(KL); G = [[arb(0)] * NK for _ in range(NK)]
    for a_ in range(NK):
        for b_ in range(a_, NK):
            s_ = arb(0)
            for r_ in range(164): s_ += C[r_][a_][0] * C[r_][b_][0] + C[r_][a_][1] * C[r_][b_][1]
            G[a_][b_] = s_; G[b_][a_] = s_
    gersh = max(up(sum((abs(x) for x in G[a_]), arb(0))) for a_ in range(NK)); diag = [up(G[a_][a_]) for a_ in range(NK)]
    Sk = [up(sum((abs(C[r_][kk][0]) + abs(C[r_][kk][1]) for r_ in range(164)), arb(0))) for kk in range(NK)]
    return dict(lam_max_G_ub=gersh, G_diag_max=max(diag), G_diag_min=min(diag), NK=NK, S_k=Sk, factor_ub=up((arb(gersh) * NK).sqrt()))
def leb2d_numeric(M_=256):
    """numeric (not rigorous) sup_w sum_p (|Lc_p| + |Ls_p|) on an M x M torus grid, for comparison."""
    th = 2 * np.pi * np.arange(M_) / M_; best = 0.0
    Cc = np.zeros((164, len(KL))); Cs = np.zeros_like(Cc)
    for r_ in range(164):
        p = CAN[r_]; m0, m1 = divmod(p, NN); f = 1.0 if cj(p) == p else 2.0
        for kk, (k0, k1) in enumerate(KL): t_ = 2 * PI * (k0 * m0 + k1 * m1) / NN; Cc[r_, kk] = f / NN ** 2 * math.cos(t_); Cs[r_, kk] = f / NN ** 2 * math.sin(t_)
    K0 = np.array([k[0] for k in KL]); K1 = np.array([k[1] for k in KL])
    for a_ in th:
        V = np.exp(1j * (np.outer(th, K1) + a_ * K0))          # [M, NK]
        best = max(best, float((np.abs(V @ Cc.T) + np.abs(V @ Cs.T)).sum(1).max()))
    return best
def stage_combine():
    import c146_arb_inputs as A, inspect
    PR = json.load(open(f'{SC}/prep.json')); recs = jl('nodes.jsonl'); A130 = {x['rank']: x for x in (json.loads(l) for l in open(f'{AD}/nodes.jsonl'))}
    byr = {}
    for x in recs: byr[x['rank']] = x
    assert sorted(byr) == list(range(164)), ('missing nodes', sorted(set(range(164)) - set(byr)))
    nbit = sum(1 for x in byr.values() if x['bitwise_perron_diagnostics']); assert nbit == 164, nbit
    L9 = lebesgue9(); log('Lambda9', L9); LB = lebesgue2d(); log('Lambda2d', json.dumps({k: v for k, v in LB.items() if k != 'S_k'}))
    eps = {r_: up(arb(x['ePsiF']) + arb(L9) * arb(x['e_rnd_sample_max']) + arb(x['mode_rnd'])) for r_, x in byr.items()}
    e2 = sum((arb(v) ** 2 for v in eps.values()), arb(0)); nodepart = up((2 * e2).sqrt() * arb(LB['factor_ub']))
    Gm = max(x['node_fro_ub'] for x in byr.values()); gF = gamA(2 * 164 + 14 + 2)
    modesum = 3 * arb(2).sqrt() * arb(Gm) * (1 + 1e-9) + 9 * arb(max(x['mode_rnd'] for x in byr.values()))   # sum_i ||mode_i||_F (9-point Parseval)
    fold = sum((arb(2).sqrt() * (gF * arb(LB['S_k'][kk]) * (1 + 4 * arb(U)) + arb(PR['fold_weight_rad'][str(kk)])) * modesum for kk in range(len(KL))), arb(0))
    dacc = up((arb(nodepart) + fold) * SAFE)
    crude = up(sum((arb(max(eps.values())) * arb(min(1.5, LB['S_k'][kk])) for kk in range(len(KL))), arb(0)))   # sum_k eps_k route (record)
    D5 = json.load(open(K.out('a150_rest.json'))); FAC = arb(D5['FAC']); DACC = 2 * FAC * arb(dacc)
    import c151_lmi_poly as P1
    src = inspect.getsource(P1.stage_combine)
    reps = [("open(K.out('a151_lmi_poly.json'), 'w')", "open(OUT153, 'w')"),
            ("os.makedirs(f'{SC}/comb', exist_ok=True)", "os.makedirs(f'{SC153}/comb', exist_ok=True)"),
            ("open(f'{SC}/comb/{f_}', 'w')", "open(f'{SC153}/comb/{f_}', 'w')"),
            ("R5.SC = f'{SC}/comb'; R5.OUT151 = f'{SC}/comb/a150_style.json';", "srcR = srcR.replace(INJ_OLD, INJ_NEW); assert srcR.count('DACC153') == 1; R5.SC = f'{SC153}/comb'; R5.OUT151 = f'{SC153}/comb/a150_style.json';"),
            ("out = dict(addendum=151,", "out = dict(addendum=153,")]
    for a_, b_ in reps:
        assert src.count(a_) == 1, a_
        src = src.replace(a_, b_)
    src = 'def combine153():' + src[len('def stage_combine():'):]
    P1.SC153 = SC; P1.OUT153 = f'{SC}/a151_style.json'
    P1.INJ_OLD = "    src = src0\n"
    P1.INJ_NEW = "    reps.append(('+ sps * sps / 8 * arb(pm[B]) for B in', '+ sps * sps / 8 * arb(pm[B]) + DACC153 for B in'))\n    src = src0\n"
    exec(compile(src, 'a151 combine (a153 patched)', 'exec'), P1.__dict__)
    res = {}
    for tag, x in (('C_acc', DACC), ('C_acc_zero_check', arb(0))):
        A.DACC153 = x; P1.combine153(); d_ = json.load(open(P1.OUT153)); res[tag] = d_['surplus']['rigorous']['layers']
    base = json.load(open(K.out('a151_lmi_poly.json')))['surplus']['rigorous']['layers']
    zero_ok = all(abs(res['C_acc_zero_check'][L] - base[L]) <= 1e-15 * abs(base[L]) + 1e-22 for L in base)
    impact = {L: base[L] - res['C_acc'][L] for L in base}
    out = dict(addendum=153, tag='U(1)-false; C-acc bound rigorous (verified binary64 + arb), conditional on bitwise reproduction of the a130 float path (checked: 164/164 Perron diagnostics)',
               Lambda9_ub=L9, Lambda2d=dict((k, v) for k, v in LB.items() if k != 'S_k'), S_k_max=max(LB['S_k']), eps_node_max=max(eps.values()), eps_node_rms=up((e2 / 164).sqrt()),
               ePsiF_max=max(x['ePsiF'] for x in byr.values()), erm_max=max(x['e_rnd_sample_max'] for x in byr.values()), modeR_max=max(x['mode_rnd'] for x in byr.values()),
               eF_tot_max=max(x['eF_tot'] for x in byr.values()), rho_max=max(x['perron']['rho'] for x in byr.values()), rho_left_max=max(x['perron']['rho_left'] for x in byr.values()),
               s_min=min(min(x['perron']['s'], x['perron']['s_left']) for x in byr.values()), node_fro_ub_max=Gm, dQW=PR['dQW'], dQW_crude=PR['dQW_crude'],
               node_part_ub=nodepart, fold_ub=up(fold), delta_acc_ub=dacc, delta_acc_sum_k_route=crude, FAC=D5['FAC'], DACC_added_to_e_B=up(DACC),
               surplus_base_A151=base, surplus_with_C_acc=res['C_acc'], impact=impact, zero_injection_reproduces_A151=zero_ok, closes={L: res['C_acc'][L] > 0 for L in base},
               wall_node_s_max=max(x['wall_s'] for x in byr.values()), rss_node_MiB_max=max(x['rss_MiB'] for x in byr.values()), generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(K.out('a153_acc.json'), 'w'), indent=1); log('A153', json.dumps({k: out[k] for k in ('delta_acc_ub', 'DACC_added_to_e_B', 'surplus_with_C_acc', 'zero_injection_reproduces_A151')}))
def stage_lebnum(): log('Lambda2d numeric (grid 256^2, not rigorous)', leb2d_numeric())
if __name__ == '__main__':
    st_ = sys.argv[1]; log('start', st_, sys.argv[2:])
    if st_ == 'smith': stage_smith()
    elif st_ == 'prep': stage_prep()
    elif st_ == 'chunk': stage_chunk(int(sys.argv[2]), None if len(sys.argv) < 4 else [int(x) for x in sys.argv[3].split(',')])
    elif st_ == 'run': sys.exit(stage_run())
    elif st_ == 'combine': stage_combine()
    elif st_ == 'lebnum': stage_lebnum()
    log('done', st_)
