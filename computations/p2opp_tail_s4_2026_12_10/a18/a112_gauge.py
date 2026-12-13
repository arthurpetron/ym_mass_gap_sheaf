"""A112 (a112_gauge.py): GAUGE-TRANSPORTED psi-frame.  Theorem J (A28, proved at t1 = 0 mod pi): U(psi) G(psi) U(psi)^* = G(0), U = (f -> f(e^{j psi} g))^{(x)3} (sym28 best combo Li-Li-Li),
[U, P_V] = [U, K] = 0, U real; K-real form U'(psi) = U_K^* U U_K = Q^T U Q (the K-mixing block must vanish; checked).  Define the transported family
    Gt(psi) = U'(psi - pi/2) G'(psi) U'(psi - pi/2)^T        (Gt(pi/2) = G'(pi/2); Gt constant in psi at t1 = 0 by Thm J + group law),
and for any L~ in V_perp the multiplier L(psi) = U'(psi - pi/2)^T L~ U'(psi - pi/2) lies in V_perp with lmin(G'(psi) + L(psi)) = lmin(Gt(psi) + L~) (orthogonal invariance).
Checks: U' orthogonality, K-block, (if data27/kc00 exists) Thm J full-matrix defect at t1 = 0; at (3pi/4, pi/64) (DATA25): lmin(Gt(pi/2 + d) + L01) for a d-grid (vs A111's untransported scan),
FD d_psi^2 Gt at pi/2 (steps pi/64, pi/32) and at pi/2 + pi/32 (step pi/32), blocks in the P/Q basis of A01 = G_01 + L01; d_psi Gt (central pi/64); same FD at (3pi/4, pi/32) (DATA25B; basis A02 = G_02 + L02).
Gt(pi/2 + d) for d in {+-pi/64, +-pi/32, +-pi/16} saved as /tmp/ym35/a112/Gt01_<d>.bin (scratch, NOT committed).  NUMERIC (FD curvature), rigorous* float64 per lmin.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, sys, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); sys.path.insert(0, HERE)
os.environ.setdefault('BTAG', 'a112_01')
from common25 import Q, npl, n
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']; from common import phis_q; sys.argv = argv
PI = math.pi; d = 14; t00 = time.time(); S = '/tmp/ym35/a112'
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(3); qs = rng.normal(size=(400, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
def u_of(psi):   # 'Li': f -> f(h g), h = e^{j psi}
    h = np.broadcast_to(np.array([np.cos(psi), 0, np.sin(psi), 0]), qs.shape); Mt, *_ = np.linalg.lstsq(Pq, phis_q(qmul(h, qs)), rcond=None)
    return Mt.T, float(np.abs(Pq @ Mt - phis_q(qmul(h, qs))).max())
UC = {}; out = dict(frame='Gt(psi) = U(psi-pi/2) G(psi) U(psi-pi/2)^T'); chk = {}
def Up(dl):
    k = round(dl, 12)
    if k in UC: return UC[k]
    u, fe = u_of(dl); ui = float(np.abs(u.imag).max()); u = u.real
    T = Q.reshape(d, d, d, n); T = np.einsum('ia,ajk...->ijk...', u, T); T = np.einsum('jb,ibk...->ijk...', u, T); T = np.einsum('kc,ijc...->ijk...', u, T)
    M = Q.T @ T.reshape(d ** 3, n); del T; gc.collect()
    Kb = float(max(np.abs(M[:npl, npl:]).max(), np.abs(M[npl:, :npl]).max())); orth = float(np.abs(M.T @ M - np.eye(n)).max())
    chk[f'{dl:.6f}'] = dict(fit_err=fe, u_imag=ui, Kblock_max=Kb, orth_defect=orth); M[:npl, npl:] = 0; M[npl:, :npl] = 0
    UC.clear()
    UC[k] = M; return M
def coefs(p): return [1.0] + [math.cos(m * p) for m in range(1, 5)] + [math.sin(m * p) for m in range(1, 5)]
def Gp(D, p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * np.fromfile(os.path.join(D, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
    return 0.5 * (F + F.T)
def Gt(D, dl):
    M = Up(dl); G = M @ Gp(D, PI / 2 + dl) @ M.T; return 0.5 * (G + G.T)
def lmin(A): return float(sl.eigh(A, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0])
def blocks(H, E, R):
    H = E.T @ H @ E; o = dict(full=nrm(H))
    for lc, r in R.items(): o[lc] = dict(PP=nrm(H[:r, :r]), PQ=nrm(H[:r, r:]), QQ=nrm(H[r:, r:]))
    return o
K0 = os.path.join(HERE, 'data27', 'kc00')
if os.path.exists(os.path.join(K0, 'C0.bin')):
    G0 = Gp(K0, PI / 2); out['thmJ_full_defect_t1=0'] = {}
    for dl in (0.3 - PI / 2, PI / 3):
        T = Gt(K0, dl); out['thmJ_full_defect_t1=0'][f'{dl:.4f}'] = dict(maxabs=float(np.abs(T - G0).max()), rel=float(np.abs(T - G0).max() / np.abs(G0).max())); del T; gc.collect()
    del G0; gc.collect(); print('thmJ', out['thmJ_full_defect_t1=0'], flush=True)
def point(D, Gpath, Lpath, tag, grid, save):
    o = {}; L = ld(Lpath); L = 0.5 * (L + L.T); G = Gt(D, 0.0); o['consistency_vs_G'] = float(np.abs(G - ld(Gpath)).max())
    w, E = sl.eigh(G + L, check_finite=False); R = {lc: int(np.sum(w < float(lc))) for lc in ('5e-05', '0.0002')}; o.update(lmin_A=float(w[0]), rank=R, Lambda={lc: float(w[r]) for lc, r in R.items()}); del w; gc.collect()
    sv(f'{S}/Gt{tag}_{0.0:+.6f}.bin', G); del G; gc.collect(); sc = {}
    for dl in grid:
        T = Gt(D, dl); sc[f'{dl:.6f}'] = lmin(T + L); print(tag, 'dl', dl, sc[f'{dl:.6f}'], flush=True)
        if abs(dl) <= PI / 16 + 1e-12: sv(f'{S}/Gt{tag}_{dl:+.6f}.bin', T)
        del T; gc.collect()
    o['lmin_transported_scan'] = sc; del L; gc.collect()
    g = lambda x: ld(f'{S}/Gt{tag}_{x:+.6f}.bin'); s1, s2 = PI / 64, PI / 32; fd = {}
    fd['d2@pi/2 step pi/64'] = blocks((g(s1) + g(-s1) - 2 * g(0.0)) / s1 ** 2, E, R)
    fd['d2@pi/2 step pi/32'] = blocks((g(s2) + g(-s2) - 2 * g(0.0)) / s2 ** 2, E, R)
    if os.path.exists(f'{S}/Gt{tag}_{PI / 16:+.6f}.bin'):
        fd['d2@pi/2+pi/32 step pi/32'] = blocks((g(PI / 16) + g(0.0) - 2 * g(s2)) / s2 ** 2, E, R)
        fd['d2@pi/2-pi/32 step pi/32'] = blocks((g(-PI / 16) + g(0.0) - 2 * g(-s2)) / s2 ** 2, E, R)
    fd['d1@pi/2 central pi/64'] = blocks((g(s1) - g(-s1)) / (2 * s1), E, R)
    for k_, v_ in fd.items(): print(tag, k_, json.dumps(v_), flush=True)
    o['fd'] = fd; del E; gc.collect(); return o
GR = [PI / 64, -PI / 64, PI / 32, -PI / 32, PI / 16, -PI / 16, PI / 8, -PI / 8, PI / 4, -PI / 4, PI / 2, -PI / 2, PI]
out['at_01'] = point(os.environ['DATA25'], '/tmp/ym35/a110/G_01.bin', '/tmp/ym35/a110/n01/L.bin', '01', GR, True)
if os.environ.get('DATA25B'):
    out['at_02'] = point(os.environ['DATA25B'], '/tmp/ym35/a111/G_02.bin', '/tmp/ym35/a111/n02/L.bin', '02', [PI / 64, -PI / 64, PI / 32, -PI / 32], False)
D1 = os.environ['DATA25']; ex = {}
for p0 in (0.37,):
    G0 = Gp(D1, p0); Gpi = Gp(D1, p0 + PI); M = Up(PI); ex['U(pi) G(psi) U(pi)^T vs G(psi+pi)'] = float(np.abs(M @ G0 @ M.T - Gpi).max()); ex['G(psi) vs G(psi+pi) (identity)'] = float(np.abs(G0 - Gpi).max())
    ex['U(pi) diag check (max offdiag)'] = float(np.abs(M - np.diag(np.diag(M))).max()); del G0, Gpi, M; gc.collect()
out['explicit_sym'] = ex; print('explicit', ex, flush=True)
out['Uprime_checks'] = chk
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, 'a112_gauge.json'), 'w'), indent=1); print('DONE', flush=True)
