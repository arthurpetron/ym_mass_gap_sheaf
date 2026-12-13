"""A113 (a113_prep.py): transported corner matrices + exact Fourier structure of the gauge-transported family Gt(psi) = U'(psi-pi/2) G'(psi) U'(psi-pi/2)^T (A112 sec. 3).
(1) Theorem-J exactness at t1 = 0, t0 = 3pi/4 + pi/64 (fresh build a113_10): ||Gt(pi/2 + d) - G'(pi/2)|| for d in {pi/16, pi/3}; build consistency vs A110 G_10, G_11.
(2) corner / FD matrices saved to /tmp/ym35/a113 (scratch, NOT committed): Gt11_+pi/16, G21 (psi = pi/2), Gt21_+pi/16, Gt02_+pi/16.
(3) Fourier structure at (3pi/4, pi/64) (A112 build k01): Gt(pi/2 + d) sampled at d_j = j pi/32, j < 32 (one period pi: U'(pi) G'(psi) U'(pi)^T = G'(psi + pi) and U'(2pi) = I give Gt(psi + pi) = Gt(psi),
    checked directly at d = 0.3); DFT in row chunks -> Gt(pi/2 + d) = A_0 + sum_k (A_k cos 2kd + B_k sin 2kd); A_k, B_k (k <= KMAX = 8) written to /tmp/ym35/a113/F01; alias tail
    Frobenius norms for k = 9..16; off-grid reconstruction at d = 0.123.  NUMERIC (structural, float64).  U(1)-false."""
import numpy as np, os, sys, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); sys.path.insert(0, HERE)
os.environ.setdefault('BTAG', 'a112_01'); os.environ.setdefault('DATA25', '/tmp/ym35/a112/k01')
from common25 import Q, npl, n
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']; from common import phis_q; sys.argv = argv
PI = math.pi; d = 14; t00 = time.time(); S = '/tmp/ym35/a113'; S2 = '/tmp/ym35/a112'; S0 = '/tmp/ym35/a110'; S1 = '/tmp/ym35/a111'
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(3); qs = rng.normal(size=(400, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
def u_of(psi):
    h = np.broadcast_to(np.array([np.cos(psi), 0, np.sin(psi), 0]), qs.shape); Mt, *_ = np.linalg.lstsq(Pq, phis_q(qmul(h, qs)), rcond=None)
    return Mt.T, float(np.abs(Pq @ Mt - phis_q(qmul(h, qs))).max())
chk = {}
def Up(dl):
    u, fe = u_of(dl); ui = float(np.abs(u.imag).max()); u = u.real
    T = Q.reshape(d, d, d, n); T = np.einsum('ia,ajk...->ijk...', u, T); T = np.einsum('jb,ibk...->ijk...', u, T); T = np.einsum('kc,ijc...->ijk...', u, T)
    M = Q.T @ T.reshape(d ** 3, n); del T; gc.collect()
    Kb = float(max(np.abs(M[:npl, npl:]).max(), np.abs(M[npl:, :npl]).max())); M[:npl, npl:] = 0; M[npl:, :npl] = 0
    chk[f'{dl:.6f}'] = dict(fit_err=fe, u_imag=ui, Kblock_max=Kb); return M
def coefs(p): return [1.0] + [math.cos(m * p) for m in range(1, 5)] + [math.sin(m * p) for m in range(1, 5)]
def Gp(D, p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * np.fromfile(os.path.join(D, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
    return 0.5 * (F + F.T)
def Gt(D, dl, M=None):
    if M is None: M = Up(dl)
    G = M @ Gp(D, PI / 2 + dl) @ M.T; return 0.5 * (G + G.T)
out = dict(); K10, K11, K21, K01, K02 = f'{S}/k10', f'{S}/k11', f'{S}/k21', f'{S2}/k01', f'{S2}/k02'
G = Gp(K10, PI / 2); out['consistency_k10_vs_G10'] = float(np.abs(G - ld(f'{S0}/G_10.bin')).max()); tj = {}
for dl in (PI / 16, PI / 3):
    T = Gt(K10, dl); tj[f'{dl:.6f}'] = dict(maxabs=float(np.abs(T - G).max()), rel=float(np.abs(T - G).max() / np.abs(G).max())); del T; gc.collect()
out['thmJ_t1=0_t0=3pi/4+pi/64'] = tj; del G; gc.collect(); print('thmJ', tj, out['consistency_k10_vs_G10'], flush=True)
G = Gp(K11, PI / 2); out['consistency_k11_vs_G11'] = float(np.abs(G - ld(f'{S0}/G_11.bin')).max()); del G; gc.collect()
G = Gp(K21, PI / 2); sv(f'{S}/G21.bin', G); del G; gc.collect()
M = Up(PI / 16)
for D, nm in ((K11, 'Gt11'), (K21, 'Gt21'), (K02, 'Gt02'), (K01, 'Gt01chk')):
    T = Gt(D, PI / 16, M)
    if nm == 'Gt01chk': out['Gt01_+pi/16_vs_A112'] = float(np.abs(T - ld(f'{S2}/Gt01_+0.196350.bin')).max())
    else: sv(f'{S}/{nm}_+0.196350.bin', T)
    del T; gc.collect()
del M; gc.collect(); print('corners saved', out, time.time() - t00, mem(), flush=True)
# (3) Fourier sampling at (3pi/4, pi/64) [and optionally (3pi/4+pi/64, pi/64) if env F11=1]
NF = 32; KMAX = 8
def fourier(D, tag):
    FD = f'{S}/F{tag}'; os.makedirs(FD, exist_ok=True); o = {}
    for j in range(NF):
        if os.path.exists(f'{FD}/s{j}.bin') and os.path.getsize(f'{FD}/s{j}.bin') == n * n * 8: continue   # resume after the memmap/AS-cap failure
        sv(f'{FD}/s{j}.bin', Gt(D, j * PI / NF)); gc.collect()
    print(tag, 'samples done', time.time() - t00, mem(), flush=True)
    T1 = Gt(D, 0.3); T2 = Gt(D, 0.3 + PI); o['period_pi_defect'] = float(np.abs(T1 - T2).max()); del T1, T2; gc.collect()
    # chunked file I/O (no memmaps: 50 maps of 60 MB exceed the 1 GiB address-space cap)
    def rd(p, r0, r1): return np.fromfile(p, dtype=np.float64, count=(r1 - r0) * n, offset=r0 * n * 8).reshape(r1 - r0, n)
    fa = [open(f'{FD}/A{k}.bin', 'wb') for k in range(KMAX + 1)]; fb = [open(f'{FD}/B{k}.bin', 'wb') for k in range(KMAX + 1)]
    tail = np.zeros(NF // 2 + 1); full = np.zeros(NF // 2 + 1); CH = 64
    for r0 in range(0, n, CH):
        r1 = min(n, r0 + CH); X = np.stack([rd(f'{FD}/s{j}.bin', r0, r1) for j in range(NF)], 0); F = np.fft.rfft(X, axis=0) / NF; del X
        for k in range(NF // 2 + 1):
            a = (1.0 if k in (0, NF // 2) else 2.0) * F[k].real; b = -2.0 * F[k].imag if 0 < k < NF // 2 else np.zeros_like(a)
            full[k] += float((a ** 2).sum() + (b ** 2).sum())
            if k <= KMAX: fa[k].write(np.ascontiguousarray(a).tobytes()); fb[k].write(np.ascontiguousarray(b).tobytes())
        del F; gc.collect()
    for f_ in fa + fb: f_.close()
    o['coef_fro'] = {k: math.sqrt(full[k]) for k in range(NF // 2 + 1)}; o['alias_tail_fro_k9_16'] = math.sqrt(sum(full[KMAX + 1:])); gc.collect()
    dl = 0.123; T = Gt(D, dl); e = 0.0
    for r0 in range(0, n, 256):
        r1 = min(n, r0 + 256); R = np.zeros((r1 - r0, n))
        for k in range(KMAX + 1):
            R += math.cos(2 * k * dl) * np.fromfile(f'{FD}/A{k}.bin', dtype=np.float64, count=(r1 - r0) * n, offset=r0 * n * 8).reshape(r1 - r0, n)
            if k: R += math.sin(2 * k * dl) * np.fromfile(f'{FD}/B{k}.bin', dtype=np.float64, count=(r1 - r0) * n, offset=r0 * n * 8).reshape(r1 - r0, n)
        e = max(e, float(np.abs(R - T[r0:r1]).max()))
    o['offgrid_recon_maxabs'] = e; o['offgrid_recon_rel'] = e / float(np.abs(T).max()); del T; gc.collect()
    for j in range(NF): os.remove(f'{FD}/s{j}.bin')
    print(tag, json.dumps(o), flush=True); return o
out['fourier_01'] = fourier(K01, '01')
if os.environ.get('F11') == '1': out['fourier_11'] = fourier(K11, '11')
out['Uprime_checks'] = chk
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, 'a113_prep.json'), 'w'), indent=1); print('DONE', flush=True)
