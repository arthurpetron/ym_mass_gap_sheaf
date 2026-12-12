"""A77 Thrust 1 (a77_complex_strip.py): exact torus symmetry of the b00 transfer block and the TRUE complex analyticity strip of the Perron data.
T(t) = sum_q A_q e^{i q.t} (A61 85 harmonics, a62_common; b00 = key (0,0), m = 1468, which is also the worst M_Z block at all 15 A75 survey points).
Z_00(t) = (1+c) P(t) - (T(t)/lam0(t))^7 is analytic wherever lam0 stays a simple isolated eigenvalue and lam0 != 0 (T^7 is entire), so the ONLY singularities of
the b00 part of G'_poly are branch points of lam0 (collisions with another eigenvalue of the non-Hermitian T(x + i y)).
(A) symmetry: all q have q0 + q1 even (=> T(t + (pi,pi)) = T(t) exactly), D4 acts by W_g T W_g^T (A56); verified at t = (0.73, 0.41) on the full b00 spectrum
    for the 16 maps {D4} x {id, +(pi,pi)}, plus the negative control (t0 + pi, t1).
(B) strip scan: at 5 points x and rays y = eta u (u up to the symmetries that fix x; y -> -y is T -> T^dagger), eta in ETAS:
    lam0 tracked by shift-invert continuation, gap_c = min |lam_j - lam0| (ARPACK k=4 nearest, same LU), ||P||_2 = |u||v|/|u^T v| (eigenvalue condition number),
    sup over 4 contour points zeta = lam0 + (|gap_c|/2) e^{i th} of ||(zeta - T)^{-1}|| (inverse power iteration, numeric lower estimate), the Kato radius
    R_loc_c(z) = sup{R : D2op_00(R) < 1 / sup_zeta ||R(zeta)||} (Lemma A perturbation bound, same D2op as A75; equals A75 R_loc_2D at eta = 0),
    ||Z_00||_F by Hutchinson (16 complex probes; numeric) and M_00 = ||W||^2 ||Z_00||_F.
(C) sizing (numeric model): global Fourier on T^2 at strip eta (a76 four_N, 16-fold symmetry) + complex-centre tube certification grid.
Labels: (A) algebra proved, numerics rigorous* (float); (B),(C) numeric. U(1)-false."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
from scipy.sparse.linalg import eigs, LinearOperator
C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time(); pi = math.pi
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b]; HL = harm_list(b)
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
NU = [(abs(q[0]) + abs(q[1]), op00rep[REPS[r]]) for q, r, gi in HL if tuple(q) != (0, 0)]
def D2op(R): return sum(math.expm1(k * R) * a for k, a in NU)
def bis(f, lo=0.0, hi=3.0):
    for _ in range(80):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
parity_even = all((q[0] + q[1]) % 2 == 0 for q, r, gi in HL); qmax = max(abs(q[0]) + abs(q[1]) for q, r, gi in HL)
def build(specs):
    """specs: list of (x0, x1, y0, y1) -> list of T(x + i y) for block b (one streaming pass over the 85 images)."""
    Ts = [np.zeros((m, m), complex) for _ in specs]
    for q, r, gi in HL:
        A = image(gi, r, b)
        for T, (x0, x1, y0, y1) in zip(Ts, specs): T += A * np.exp(1j * (q[0] * (x0 + 1j * y0) + q[1] * (x1 + 1j * y1)))
        del A
    return Ts
out = dict(label='(A) proved algebra + rigorous* (float) spectra; (B),(C) numeric', U1='U(1)-false', block=b, m=m, nharm=len(HL), qmax_l1=qmax, parity_q0_plus_q1_even=parity_even)
# ---- (A) symmetry
t = (0.73, 0.41); D4 = [(s0 * t[i], s1 * t[1 - i], f'{"+-"[s0<0]}t{i},{"+-"[s1<0]}t{1-i}') for i in (0, 1) for s0 in (1, -1) for s1 in (1, -1)]
MAPS = [(a0, a1, lab) for a0, a1, lab in D4] + [(a0 + pi, a1 + pi, lab + '+(pi,pi)') for a0, a1, lab in D4] + [(t[0] + pi, t[1], 'CONTROL t0+pi')]
spec = []; Tbase = None; dtrans = None
for g0 in range(0, len(MAPS), 9):
    grp = MAPS[g0:g0 + 9]; Ts = build([(a0, a1, 0.0, 0.0) for a0, a1, lab in grp])
    for (a0, a1, lab), T in zip(grp, Ts):
        h = float(np.abs(T - T.conj().T).max()); w = np.linalg.eigvalsh(0.5 * (T + T.conj().T))
        if lab == '+t0,+t1': Tbase = T.copy()
        if lab == '+t0,+t1+(pi,pi)' and Tbase is not None: dtrans = float(np.abs(T - Tbase).max() / np.abs(Tbase).max())
        spec.append((lab, w, h))
    del Ts; log('sym group', g0)
w0 = spec[0][1]; sym = [dict(map=lab, max_eig_diff=float(np.abs(w - w0).max()), rel=float(np.abs(w - w0).max() / np.abs(w0).max()), herm_err=h, l0=float(w[-1])) for lab, w, h in spec]
del Tbase
out['symmetry'] = dict(t=t, maps=sym, T_translation_pi_pi_max_rel=dtrans, verified_order=1 + sum(1 for s in sym[1:] if s['rel'] < 1e-13 and not s['map'].startswith('CONTROL')),
                       control_fails=[s for s in sym if s['map'].startswith('CONTROL')][0]['rel'] > 1e-6)
log('SYM', json.dumps(out['symmetry'])[:900])
# ---- (B) strip scan
ETAS = [0.0, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0]
PTS = [('V_00', 0.0, 0.0, [(1, 0), (1, 1)]), ('dm', pi / 4 + 0.02, pi / 4 + 0.02, [(1, 0), (1, 1), (1, -1)]), ('I1', pi / 2, pi / 4, [(1, 0), (0, 1), (1, 1), (1, -1)]),
       ('V_pp', pi / 2, pi / 2, [(1, 0), (1, 1), (1, -1)]), ('V_pi0', pi, 0.0, [(1, 0), (1, 1)])]
rng = np.random.default_rng(77); PR = (rng.standard_normal((m, 16)) + 1j * rng.standard_normal((m, 16))) / math.sqrt(2)
def analyse(T, lam_prev):
    I = np.eye(m); lam_prev = lam_prev + 1e-6 * (1 + 1j); lu = sl.lu_factor(T - lam_prev * I, check_finite=False)
    op = LinearOperator((m, m), matvec=lambda x: sl.lu_solve(lu, x, check_finite=False), dtype=complex)
    ev = eigs(T, k=4, sigma=lam_prev, OPinv=op, which='LM', return_eigenvectors=False, tol=1e-12, maxiter=2000)
    ev = sorted(ev, key=lambda z: abs(z - lam_prev)); lam = ev[0]; gap = float(min(abs(z - lam) for z in ev[1:]))
    v = rng.standard_normal(m) + 0j; u = v.copy()
    for _ in range(4):
        v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
    lam = (u @ (T @ v)) / (u @ v); resr = float(np.linalg.norm(T @ v - lam * v)); Pn = 1.0 / abs(u @ v); del lu
    rmax = 0.0
    for th in np.arange(4) * (2 * pi / 4):
        zeta = lam + 0.5 * gap * np.exp(1j * th); lz = sl.lu_factor(zeta * I - T, check_finite=False); x = rng.standard_normal(m) + 1j * rng.standard_normal(m); s = 0.0
        for _ in range(5):
            y = sl.lu_solve(lz, x, check_finite=False); s = np.linalg.norm(y) / np.linalg.norm(x); x = sl.lu_solve(lz, y, trans=2, check_finite=False); x /= np.linalg.norm(x)
        rmax = max(rmax, float(s)); del lz
    Rc = bis(lambda R: D2op(R) < 1.0 / rmax)
    X = PR.copy()
    for _ in range(7): X = (T @ X) / lam
    Zx = (1 + C0c) * np.outer(v, u @ PR) / (u @ v) - X; zF = float(math.sqrt(np.mean(np.sum(np.abs(Zx) ** 2, axis=0))))
    return dict(lam0=[lam.real, lam.imag], abs_lam0=abs(lam), gap_c=gap, gap_rel=gap / abs(lam), P_norm=Pn, eig_res=resr, sup_resolvent=rmax, Rloc_c=Rc, ZF00=zF, M00=WN2 * zF), lam
scan = []
for name, x0, x1, dirs in PTS:
    for u in dirs:
        tp = time.time(); Ts = build([(x0, x1, e * u[0], e * u[1]) for e in ETAS]); rows = []; lam = None
        for e, T in zip(ETAS, Ts):
            if lam is None: lam = np.linalg.eigvalsh(0.5 * (T + T.conj().T))[-1] + 0j
            try: rec, lam = analyse(T, lam)
            except Exception as ex: rec = dict(error=str(ex)[:200])
            rec['eta'] = e; rows.append(rec)
        del Ts; sc = dict(point=name, x=[x0, x1], u=list(u), rows=rows, wall_s=round(time.time() - tp, 1)); scan.append(sc)
        log('RAY', name, u, json.dumps([(r['eta'], round(r.get('gap_c', -1), 4), round(r.get('P_norm', -1), 3), round(r.get('Rloc_c', -1), 4), round(r.get('M00', -1), 1)) for r in rows]))
out['ETAS'] = ETAS; out['scan'] = scan
# ---- (C) sizing
SEC_PT = 2482.54 / 202; TAIL = 2.0e-4; AREA = pi ** 2 / 4; SEC_CENTRE = 21.19 + 3.0
def four_N(eta, M):
    for N in range(16, 40000, 16):
        K = N // 2; e = math.exp(-eta); A_all = (1 + e) / (1 - e); A_out = 2 * e ** (K + 1) / (1 - e)
        B_out = 2 * sum(k * k * e ** k for k in range(K + 1, K + 6000)); B_in = 2 * sum(k * k * e ** k for k in range(1, K + 1))
        if 2 * M * (B_out * A_all + B_in * A_out) <= TAIL: return N
    return None
summ = []
for e in ETAS[1:]:
    rows = [r for sc in scan for r in sc['rows'] if r['eta'] == e and 'gap_c' in r]; r0 = {(sc['point'], tuple(sc['u'])): sc['rows'][0] for sc in scan}
    ratio = max(r['M00'] / r0[(sc['point'], tuple(sc['u']))]['M00'] for sc in scan for r in sc['rows'] if r['eta'] == e and 'M00' in r)
    rlc = min(r['Rloc_c'] for sc in scan for r in sc['rows'] if r['eta'] <= e and 'Rloc_c' in r)
    Mm = 927.0 * ratio; N = four_N(e, Mm); hrs = N * N / 16 * SEC_PT / 3600 if N else None
    s = 0.95 * rlc / math.sqrt(2); ncent = (AREA / (2 * s) ** 2) * max(1.0, (2 * e) / (2 * s)) ** 2 / 2 if s > 0 else float('inf')
    summ.append(dict(eta=e, min_gap_rel=min(r['gap_rel'] for r in rows), max_P_norm=max(r['P_norm'] for r in rows), max_M00=max(r['M00'] for r in rows),
                     M00_ratio_to_real=ratio, M_model=Mm, N_per_dim=N, fourier_hours=hrs, min_Rloc_c_upto_eta=rlc, cert_centres=ncent, cert_hours=ncent * SEC_CENTRE / 3600))
out['sizing'] = summ
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=r_.ru_maxrss / 1024, cpu_s=r_.ru_utime, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(HERE, 'a77_complex_strip.json'), 'w'), indent=1)
for s_ in summ: log('SIZE', json.dumps(s_))
