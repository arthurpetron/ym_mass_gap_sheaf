"""A128 (a128_corner.py TAG T0 T1): exact D'(t, psi) = G'_poly - G'_hard = P_V[-sum_{dropped} r_k x_k(psi) x_k(psi)^*] (K-real basis, as A118) at a real
corner t of the 3D slab, for psi in pi/2 + j pi/16, j in argv[4] (comma list).  T_b(t) = exact Fourier sum (A120/A121 caches, psi-free); per block eigh, Perron excluded,
dropped = |r| < 1e-7; N_b = V diag(-r_drop) V^* staged to /tmp/ym35/a128 (psi-free); per psi: M = sum_b S_b(psi) N_b S_b(psi)^*, P_V, K-real, eigvalsh.
Also counts negative modes (validity).  rigorous* (float64).  U(1)-false."""
import numpy as np, sys, os, json, math, time, resource, gc, scipy.sparse as sp
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE); from common18 import Data
d = 14; n = 2744; PI = math.pi; CUT = 1e-7; t00 = time.time()
TAG = argv[1]; t = (float(eval(argv[2])), float(eval(argv[3]))); JS = [int(x) for x in argv[4].split(',')]
SC = '/tmp/ym35/a128'; os.makedirs(SC, exist_ok=True)
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_'))
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]
def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
def Tb(b):
    m = sizes[b]; A = np.zeros((m, m), complex)
    for k in half:
        X = np.fromfile(cf(keys[b], k), dtype=np.complex128).reshape(m, m); e = np.exp(1j * (k[0] * t[0] + k[1] * t[1])); A += e * X
        if k != (0, 0): A += np.conj(e) * X.conj().T
        del X
    return 0.5 * (A + A.conj().T)
b0 = keys.index((0, 0)); lam00 = np.linalg.eigvalsh(Tb(b0)); s0 = float(lam00[-1]) ** 7
info = dict(tag=TAG, t=list(t), lam0=float(lam00[-1]), s0=s0); cnt = dict(neg=0, drop=0, kept=0); lmin_T = np.inf
fN = open(f'{SC}/N_{TAG}.bin', 'wb')
for b in range(len(keys)):
    lam, V = np.linalg.eigh(Tb(b)); r = lam ** 7 / s0; lmin_T = min(lmin_T, float(lam[0]))
    if b == b0: r[int(np.argmax(lam))] = 0.0
    drop = (np.abs(r) < CUT) & (r != 0); cnt['neg'] += int((lam < 0).sum()); cnt['drop'] += int(drop.sum()); cnt['kept'] += int((np.abs(r) >= CUT).sum())
    Vd = V[:, drop]; N = (Vd * (-r[drop])) @ Vd.conj().T; del V, Vd; fN.write(np.ascontiguousarray(N).tobytes()); del N
fN.close(); info.update(counts=cnt, lmin_T_all_blocks=lmin_T); print('staged', json.dumps(info), round(time.time() - t00), rss(), mem(), flush=True)
off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]).astype(np.int64)
S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); rem = [a for a in range(4) if a != S0i]
Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = Z['Pi1']; npl = Z['Q0'].shape[1] + Z['Q1'].shape[1]; del Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1
dd = _D(); res = {}
for j in JS:
    psi = PI / 2 + j * PI / 16; ph = phis_q(np.array([math.sin(psi), 0, math.cos(psi), 0]))[0]; M = np.zeros((n, n), complex)
    for b, key in enumerate(keys):
        m = sizes[b]; N = np.fromfile(f'{SC}/N_{TAG}.bin', dtype=np.complex128, count=m * m, offset=int(off[b]) * 16).reshape(m, m)
        I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I] * ph[ix[S0i]]
        u_, inv = np.unique(row, return_inverse=True); Sr = sp.csr_matrix((y, (inv, np.arange(len(I)))), shape=(len(u_), len(I)))
        W = Sr @ N; del N; M[np.ix_(u_, u_)] += (Sr @ (W.conj().T)).conj().T; del W
    Pr = dd.PVfull(np.ascontiguousarray(M.real)); A = Q.T @ (Pr @ Q); del Pr
    Pi = dd.PVfull(np.ascontiguousarray(M.imag)); del M; B = Q.T @ (Pi @ Q); del Pi
    G = np.empty((n, n)); G[:npl, :npl] = A[:npl, :npl]; G[npl:, npl:] = A[npl:, npl:]; G[:npl, npl:] = -B[:npl, npl:]; G[npl:, :npl] = B[npl:, :npl]
    lk = float(np.sqrt(np.linalg.norm(A[:npl, npl:]) ** 2 + np.linalg.norm(B[:npl, :npl]) ** 2)); del A, B; gc.collect()
    asym = float(np.abs(G - G.T).max()); w = np.linalg.eigvalsh(0.5 * (G + G.T)); del G; gc.collect()
    res[str(j)] = dict(psi=psi, lmin=float(w[0]), lmax=float(w[-1]), op=float(max(-w[0], w[-1])), asym=asym, Kleak=lk)
    print('psi', j, json.dumps(res[str(j)]), round(time.time() - t00), rss(), mem(), flush=True)
os.remove(f'{SC}/N_{TAG}.bin')
info.update(D=res, maxrss_MiB=rss(), wall_s=time.time() - t00, memavail_end=mem())
json.dump(info, open(os.path.join(HERE, f'a128_corner_{TAG}.json'), 'w'), indent=1); print('DONE', flush=True)
