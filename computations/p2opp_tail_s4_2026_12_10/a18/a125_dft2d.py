"""A125 (a125_dft2d.py): resumable 2D torus-DFT node evaluator for G'_poly on |z_j - t_j*| = R (j = 0, 1), C1 centre t* = (3pi/4 + pi/128, pi/128), psi = pi/2.
Same holomorphic evaluator as a122_dft1d.py (node() copied verbatim: T_b(z) = A_b(z) + A_b(conj z)^H - T_{b,0}^H from the exact A120/A121 Fourier coefficients, Riesz P0,
F_00 = (c+1) P0 - T^7/s0, F_b = -T_b^7/s0, S = Phi Kh, PV, complex-linear K-real map, H = E^T G E).  Torus point p = m0*N + m1, z_j = t_j* + R exp(2 pi i m_j / N).
Conjugate symmetry F(conj z) = F(z)^* (Hermitian-coefficient Fourier sums): only canonical points p <= conj(p) are evaluated (N^2/2 + 2 for even N).
Disk: pass1 A-files are ~456 MB per torus point, so a full N=18 grid (324 points, ~148 GB) cannot be staged at once; each batch stages only its nodes and their conjugates in
/tmp/ym35/a125/A, evaluates, saves H{p}r/H{p}i (n x n float64, ~60 MB each) to /tmp/ym35/a125/nodes with nodes.jsonl, then deletes its A-files.  Resume = rerun with the next range.
Usage: a125_dft2d.py batch N R k0 k1   (canonical node ranks [k0, k1))  |  a125_dft2d.py check   (A122 node 2 re-evaluated through this code path vs /tmp/ym35/a122/H2{r,i}.bin).
Not committed: anything under /tmp/ym35/a125.  rigorous* (float64) downstream (Cholesky lemma on the DFT coefficients, A126).  U(1)-false."""
import numpy as np, sys, os, json, math, time, resource, gc
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE)
SC = '/tmp/ym35/a125/A'; ND = '/tmp/ym35/a125/nodes'; os.makedirs(SC, exist_ok=True); os.makedirs(ND, exist_ok=True); t00 = time.time(); PI = math.pi
d = 14; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444; TS = (3 * PI / 4 + PI / 128, PI / 128)
stage = argv[1]
if stage == 'batch':
    NN = int(argv[2]); R = float(eval(argv[3])); K0, K1 = int(argv[4]), int(argv[5])
    def cj(p): m0, m1 = divmod(p, NN); return ((-m0) % NN) * NN + (-m1) % NN
    CAN = [p for p in range(NN * NN) if p <= cj(p)]; assert len(CAN) == NN * NN // 2 + 2
    POINTS = {}
    for p in range(NN * NN):
        m0, m1 = divmod(p, NN); POINTS[p] = (TS[0] + R * np.exp(2j * PI * m0 / NN), TS[1] + R * np.exp(2j * PI * m1 / NN))
    done = set()
    if os.path.exists(f'{ND}/nodes.jsonl'):
        for l in open(f'{ND}/nodes.jsonl'):
            j_ = json.loads(l)
            if j_.get('N') == NN and abs(j_.get('R') - R) < 1e-15: done.add(j_['p'])
    todo = [p for p in CAN[K0:K1] if p not in done]
    def conjidx(p): return cj(p)
else:
    a = [json.loads(l) for l in open('/tmp/ym35/a122/nodes.jsonl')]; z2 = [x for x in a if x['node'] == 2][-1]['z']; z = (complex(*z2[0]), complex(*z2[1]))
    POINTS = {0: z, 1: (z[0].conjugate(), z[1].conjugate())}; todo = [0]; NN = 0; R = 0.0
    def conjidx(p): return 1 - p
NODES = POINTS
half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_'))
assert len(half) == 43 and (0, 0) in half
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]).astype(np.int64)
def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
def pass1(pts):
    Ph = np.array([[np.exp(1j * (k[0] * POINTS[p][0] + k[1] * POINTS[p][1])) for k in half] for p in pts])
    fo = [open(f'{SC}/A{p}.bin', 'wb') for p in pts]
    for key, m in zip(keys, sizes):
        hh = max(8, int(60e6 / (43 * m * 16)))
        for r0 in range(0, m, hh):
            r1 = min(m, r0 + hh); X = np.empty((43, (r1 - r0) * m), complex)
            for q, k in enumerate(half): X[q] = np.fromfile(cf(key, k), dtype=np.complex128, count=(r1 - r0) * m, offset=r0 * m * 16)
            Y = Ph @ X; del X
            for i, f in enumerate(fo): f.write(Y[i].tobytes())
            del Y
    for f in fo: f.close()
    log('pass1 done', len(pts), 'points')
import scipy.sparse as sp, scipy.linalg as sl
from common18 import Data
S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); ph = phis_q(np.array([1.0, 0, 0.0, 0]))[0]
Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = Z['Pi1']; npl = Z['Q0'].shape[1] + Z['Q1'].shape[1]; del Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1
dd = _D(); rem = [a for a in range(4) if a != S0i]
E = np.fromfile('/tmp/ym35/a122/E.bin').reshape(n, n); r = json.load(open('/tmp/ym35/a122/E.json'))['rank']
def ldA(i, b): return np.fromfile(f'{SC}/A{i}.bin', dtype=np.complex128, count=sizes[b] ** 2, offset=int(off[b]) * 16).reshape(sizes[b], sizes[b])
def T_of(i, b):
    key = keys[b]; T0 = np.fromfile(cf(key, (0, 0)), dtype=np.complex128).reshape(sizes[b], sizes[b])
    T = ldA(i, b); T += ldA(conjidx(i), b).conj().T; T -= T0.conj().T; return T
def pw7(T): T2 = T @ T; T4 = T2 @ T2; T6 = T4 @ T2; del T2, T4; T7 = T6 @ T; return T7
def node(i):
    tn = time.time(); z = NODES[i]; M = np.zeros((n, n), complex); b0 = keys.index((0, 0))
    T = T_of(i, b0); w, vl, vr = sl.eig(T, left=True, right=True); j0 = int(np.argmax(w.real)); lam0 = w[j0]; ws = np.sort_complex(w)[::-1]
    oth = np.delete(w, j0); gap = float(np.min(np.abs(oth - lam0))); rmax = float(np.max(np.abs(oth)))
    v = vr[:, j0]; u = vl[:, j0]; P0 = np.outer(v, u.conj()) / (u.conj() @ v); del vl, vr
    s0 = lam0 ** 7; per = dict(lam0=[lam0.real, lam0.imag], gap_to_rest=gap, max_abs_other=rmax, resid=float(np.linalg.norm(T @ v - lam0 * v)))
    T7 = pw7(T); F = (c + 1) * P0 - T7 / s0; per['proj_idem_err'] = float(np.abs(P0 @ P0 - P0).max()); per['commute_err'] = float(np.abs(T @ P0 - P0 @ T).max()); del T, T7, P0
    Fs = {b0: F}
    for b, key in enumerate(keys):
        if b != b0: T = T_of(i, b); F = -pw7(T) / s0; del T
        else: F = Fs.pop(b0)
        I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I] * ph[ix[S0i]]
        u_, inv = np.unique(row, return_inverse=True); Sr = sp.csr_matrix((y, (inv, np.arange(len(I)))), shape=(len(u_), len(I)))
        W = Sr @ F; del F; Mr_ = (Sr @ (W.conj().T)).conj().T; del W
        M[np.ix_(u_, u_)] += Mr_; del Mr_
    M[np.diag_indices(n)] -= tau / n
    Pr = dd.PVfull(np.ascontiguousarray(M.real)); A = Q.T @ (Pr @ Q); del Pr
    Pi = dd.PVfull(np.ascontiguousarray(M.imag)); del M; B = Q.T @ (Pi @ Q); del Pi; gc.collect()
    Gr = np.empty((n, n)); Gi = np.empty((n, n))
    Gr[:npl, :npl] = A[:npl, :npl]; Gr[npl:, npl:] = A[npl:, npl:]; Gr[:npl, npl:] = -B[:npl, npl:]; Gr[npl:, :npl] = B[npl:, :npl]
    Gi[:npl, :npl] = B[:npl, :npl]; Gi[npl:, npl:] = B[npl:, npl:]; Gi[:npl, npl:] = A[:npl, npl:]; Gi[npl:, :npl] = -A[npl:, :npl]; del A, B
    asym = float(max(np.abs(Gr - Gr.T).max(), np.abs(Gi - Gi.T).max())); Gr = 0.5 * (Gr + Gr.T); Gi = 0.5 * (Gi + Gi.T)
    return Gr, Gi, dict(node=i, z=[[z[0].real, z[0].imag], [z[1].real, z[1].imag]], s0=[s0.real, s0.imag], perron=per, asym=asym, wall_s=time.time() - tn)

pts = sorted(set(todo) | {conjidx(p) for p in todo}); log('todo', len(todo), 'nodes; staging', len(pts), 'points')
if todo: pass1(pts)
for p in todo:
    Gr, Gi, info = node(p)
    Hr = E.T @ Gr @ E; del Gr; Hi = E.T @ Gi @ E; del Gi
    if stage == 'check':
        Rr = np.fromfile('/tmp/ym35/a122/H2r.bin').reshape(n, n); Ri = np.fromfile('/tmp/ym35/a122/H2i.bin').reshape(n, n)
        info.update(check_r=float(np.abs(Hr - Rr).max()), check_i=float(np.abs(Hi - Ri).max()), ref_r=float(np.abs(Rr).max()), ref_i=float(np.abs(Ri).max())); del Rr, Ri
        log('CHECK', json.dumps(info)); break
    np.ascontiguousarray(Hr).tofile(f'{ND}/H{p}r.bin'); np.ascontiguousarray(Hi).tofile(f'{ND}/H{p}i.bin'); del Hr, Hi
    info.update(p=p, N=NN, R=R, m=list(divmod(p, NN))); open(f'{ND}/nodes.jsonl', 'a').write(json.dumps(info) + '\n'); log('node', json.dumps(info))
for p in pts:
    try: os.remove(f'{SC}/A{p}.bin')
    except FileNotFoundError: pass
log('batch done')
