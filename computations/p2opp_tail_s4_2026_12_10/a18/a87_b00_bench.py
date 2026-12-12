"""A87 Goal 1 (a87_b00_bench.py): real-axis (y = 0) b00 evaluator for the eta = 0.20 global Fourier pass.
Per sample point x in Delta_2D the Fourier pass needs the full matrix Z00(x) = (1 + c) P(x) - (T(x)/lam0(x))^7 (c = 0.715; A71/A74 pipeline; the fft2 over the
N x N grid of matrix slices then L_psi on the in-band coefficients).  On the real axis T(x) = B0 + sum_{q in H} (e^{iq.x} B_q + e^{-iq.x} B_q^dagger) is Hermitian (A_{-q} = A_q^dagger, checked),
so with U = sum_q e^{iq.x} B_q (ONE zgemm, K = |H| = 42 half-set slots, column-chunked from a staged file) T = B0 + U + U^dagger and, from ONE Hermitian eigendecomposition T = V diag(w) V^dagger,
  Z00(x) = c v0 v0^dagger - sum_{j >= 1} (w_j / w_0)^7 v_j v_j^dagger      (EXACT identity: P = v0 v0^dagger, T^7 = V w^7 V^dagger; proved).
Reference = A74/A85 evaluator: 85-image direct sum (a62_common image()), Perron by LU inverse iteration (perron_at), Z_ref = (1 + c) P - T7(T) / lam^7 (4 zgemm).
Also: rank r(eps) of the truncated spectral form (dropped Frobenius mass sqrt(sum_{dropped} (w_j/w_0)^14) <= eps ||Z||_F; exact tail, proved), for the storage plan.
Labels: timings numeric; agreement rigorous* (float) style checks at the sampled points only; U(1)-false; ||W||^2 = 4.1114 (A64) caveat (enters only downstream)."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
C0c = 0.715; pi = math.pi; t00 = time.time(); OUT = '/tmp/ym35/a87'; os.makedirs(OUT, exist_ok=True)
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]; M2 = m * m; HL = harm_list(b00)
QL = [tuple(q) for q, r, gi in HL]; QH = sorted(set(q for q in QL if q[0] > 0 or (q[0] == 0 and q[1] > 0))); slot = {(0, 0): 0}; slot.update({q: i + 1 for i, q in enumerate(QH)}); NS = len(QH) + 1
assert set(QL) == set((-q[0], -q[1]) for q in QL)
# ---- stage half set to /tmp (accumulate repeated images) ----
ts = time.time(); BF = open(OUT + '/B00.tmp', 'w+b'); BF.truncate(NS * M2 * 16); done = set(); herm_chk = 0.0; minus = {}
def Bget(s): BF.seek(s * M2 * 16); return np.frombuffer(BF.read(M2 * 16), complex).reshape(m, m)
for q, r, gi in HL:
    q = tuple(q)
    if q in slot:
        A = image(gi, r, b00); s = slot[q]; X = A + Bget(s) if s in done else A; BF.seek(s * M2 * 16); BF.write(np.ascontiguousarray(X).tobytes()); done.add(s); del A, X
assert len(done) == NS
for q, r, gi in HL:      # check A_{-q} = A_q^dagger on 3 harmonics
    q = tuple(q)
    if q not in slot and len(minus) < 3:
        A = image(gi, r, b00); Bq = Bget(slot[(-q[0], -q[1])]); minus[str(q)] = float(np.abs(A - Bq.conj().T).max() / max(np.abs(Bq).max(), 1e-300)); del A, Bq
B0 = Bget(0).copy(); b0h = float(np.abs(B0 - B0.conj().T).max()); BF.flush(); t_stage = time.time() - ts; log('STAGED', NS, 'slots', round(t_stage, 1), 's; A_-q vs A_q^H', minus, 'B0 herm', b0h)
CC = 1 << 15
def build_group(xs):
    E = np.array([[np.exp(1j * (q[0] * x[0] + q[1] * x[1])) for q in QH] for x in xs]); G = len(xs); U = np.empty((G, M2), complex); S = np.empty((NS - 1, CC), complex)
    for c0 in range(0, M2, CC):
        c1 = min(M2, c0 + CC); w = c1 - c0
        for i in range(NS - 1): BF.seek(((i + 1) * M2 + c0) * 16); S[i, :w] = np.frombuffer(BF.read(w * 16), complex)
        U[:, c0:c1] = E @ S[:, :w]
    out = []
    for g in range(G):
        Ug = U[g].reshape(m, m); T = B0 + Ug + Ug.conj().T; out.append(T)
    del U; return out
def fast_Z(T, driver='evd'):
    w, V = sl.eigh(T, driver=driver, check_finite=False, overwrite_a=False); l0 = w[-1]; s = (w[:-1] / l0) ** 7
    Vs = V[:, :-1] * s; Z = V[:, :-1] @ Vs.conj().T; Z *= -1.0; v0 = V[:, -1]; Z += C0c * np.outer(v0, v0.conj()); return Z, w, V
def T7(T): X = T @ T; X = X @ T; X = X @ X; return X @ T
def perron_at(T, v, u, sig):
    for it in range(15):
        lu = sl.lu_factor(T - sig * np.eye(m), check_finite=False)
        v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
        lm = (u @ (T @ v)) / (u @ v); rr = float(np.linalg.norm(T @ v - lm * v)); sig = lm
        if rr < 1e-13 * abs(lm): break
    return lm, np.outer(v, u) / (u @ v), it + 1
def ref_T(x):
    T = np.zeros((m, m), complex)
    for q, r, gi in HL: A = image(gi, r, b00); T += A * np.exp(1j * (q[0] * x[0] + q[1] * x[1])); del A
    return T
PTS = [('V(pi,0)', (pi, 0.0)), ('dm', (0.8053981633974483, 0.8053981633974483)), ('I1', (pi / 2, pi / 4)), ('E0', (3 * pi / 4, 0.0)), ('V(0,0)', (0.0, 0.0)),
       ('V(pi/2,pi/2)', (pi / 2, pi / 2)), ('E0(pi/2,0)', (pi / 2, 0.0)), ('Ea(3pi/4,pi/4)', (3 * pi / 4, pi / 4)), ('Ed(pi/8,pi/8)', (pi / 8, pi / 8)), ('gen(2.0,0.6)', (2.0, 0.6))]
rows = []; tg = time.time(); Ts = build_group([p[1] for p in PTS]); t_build = (time.time() - tg) / len(PTS); log('GROUP BUILD', len(PTS), 'pts', round(t_build, 3), 's/pt')
EPSS = (1e-10, 1e-12, 1e-14)
for (nm, x), T in zip(PTS, Ts):
    rec = dict(name=nm, x=list(x)); t = time.time(); Tr = ref_T(x); rec['t_ref_build'] = time.time() - t
    sc = float(np.abs(Tr).max()); rec['build_relerr'] = float(np.abs(T - Tr).max()) / sc; rec['T_imag_rel'] = float(np.abs(Tr.imag).max()) / sc; rec['T_herm_rel'] = float(np.abs(Tr - Tr.conj().T).max()) / sc
    Th = 0.5 * (T + T.conj().T)
    t = time.time(); Zf, w, V = fast_Z(Th, 'evd'); rec['t_fast_evd'] = time.time() - t
    t = time.time(); Zr2, w2, _ = fast_Z(Th, 'evr'); rec['t_fast_evr'] = time.time() - t; rec['evr_vs_evd'] = float(np.abs(Zr2 - Zf).max() / np.abs(Zf).max()); del Zr2, _
    t = time.time(); wv = sl.eigh(Th, eigvals_only=True, check_finite=False); rec['t_eigvals_only'] = time.time() - t
    v0 = V[:, -1].astype(complex); t = time.time(); lam, P, it = perron_at(Tr, v0, v0.conj().copy(), w[-1]); Zr = (1 + C0c) * P - T7(Tr) / lam ** 7; rec['t_ref_Z'] = time.time() - t; rec['ref_iters'] = it
    zs = float(np.abs(Zr).max()); rec['Z_relerr_max'] = float(np.abs(Zf - Zr).max()) / zs; rec['Z_relerr_F'] = float(np.linalg.norm(Zf - Zr) / np.linalg.norm(Zr)); rec['lam_absdiff'] = float(abs(lam - w[-1])); rec['lam_imag_ref'] = float(abs(lam.imag))
    rec.update(l0=float(w[-1]), l1=float(w[-2]), wmin=float(w[0]), max_ratio_nonperron=float(max(abs(w[-2]), abs(w[0])) / w[-1]), ZF=float(np.linalg.norm(Zr)))
    s2 = np.sort(((w[:-1] / w[-1]) ** 14))[::-1]; tail = np.sqrt(np.cumsum(s2[::-1])[::-1]); ZF = rec['ZF']
    rec['rank'] = {str(e): int(1 + np.argmax(np.append(tail, 0.0)[1:] <= e * ZF)) + 1 for e in EPSS}   # +1 for the Perron vector
    rec['t_Zwrite'] = None; t = time.time(); open(OUT + '/zw.tmp', 'wb').write(np.ascontiguousarray(Zf).tobytes()); rec['t_Zwrite'] = time.time() - t
    rows.append(rec); log('PT', json.dumps({k: (round(v, 4) if isinstance(v, float) and abs(v) > 1e-3 else v) for k, v in rec.items()}))
    del Tr, Th, Zf, V, Zr, P
os.remove(OUT + '/zw.tmp')
import resource
tpp = [t_build + r['t_fast_evd'] for r in rows]; NPT = 5776
summ = dict(build_s_per_pt_group10=t_build, fast_evd_s_mean=float(np.mean([r['t_fast_evd'] for r in rows])), fast_evr_s_mean=float(np.mean([r['t_fast_evr'] for r in rows])),
            ref_build_s_mean=float(np.mean([r['t_ref_build'] for r in rows])), ref_Z_s_mean=float(np.mean([r['t_ref_Z'] for r in rows])),
            fast_total_s_per_pt=float(np.mean(tpp)), ref_total_s_per_pt=float(np.mean([r['t_ref_build'] + r['t_ref_Z'] for r in rows])),
            max_Z_relerr_max=max(r['Z_relerr_max'] for r in rows), max_Z_relerr_F=max(r['Z_relerr_F'] for r in rows), max_build_relerr=max(r['build_relerr'] for r in rows),
            max_T_imag_rel=max(r['T_imag_rel'] for r in rows), hours_5776_fast=float(np.mean(tpp)) * NPT / 3600, hours_5776_A86_model=NPT * 2482.54 / 202 / 3600,
            rank_max={str(e): max(r['rank'][str(e)] for r in rows) for e in EPSS}, rank_mean={str(e): float(np.mean([r['rank'][str(e)] for r in rows])) for e in EPSS})
summ['storage_GB_fullZ_5776'] = NPT * M2 * 16 / 1e9; summ['storage_GB_herm_half_5776'] = NPT * M2 * 8 / 1e9
summ['storage_GB_lowrank_5776'] = {e: NPT * (summ['rank_max'][e] * m * 16 + summ['rank_max'][e] * 8) / 1e9 for e in summ['rank_max']}
out = dict(label='timings numeric; agreement checks rigorous* (float) at 10 sampled points; U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', m=m, NS=NS, C0c=C0c,
           stage_s=t_stage, A_minus_q_check=minus, B0_herm=b0h, summary=summ, points=rows, maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a87_b00_bench.json'), 'w'), indent=1); log('SUMMARY', json.dumps(summ))
