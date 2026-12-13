"""A122 (a122_dft1d.py): first live 145-block complex G'_poly(z0, z1) evaluator and 1D complex-circle Taylor DFT on |z_j - t_j*| = R = pi/16 (C1 centre t* = (3pi/4 + pi/128, pi/128), psi = pi/2).
G'_poly(z) = sym U^H P_V[ S F(z) S^H - tau/n I ] U  (U = Q diag(1, i): complex-LINEAR extension of the build25 K-real map; S = Phi Kh: one nonzero per column (psi contraction),
F_b(z) = -T_b(z)^7 / s0(z) (b != Perron), F_00(z) = (c + 1) P0(z) - T_00(z)^7 / s0(z), P0 = v vl^H / (vl^H v) the holomorphic Riesz (biorthogonal) Perron projector, s0 = lam0(z)^7, c = 0.715.
T_b(z) = A_b(z) + A_b(conj z)^H - T_{b,0}^H with A_b(z) = sum_{43 half k} e^{ik.z} T_{b,k} (A119-A121 exact Fourier coefficients, /tmp/ym35/a12{0,1}/Tk, read-only) -> entire in z.
Stages: basis | pass1 | pass2 j.. | dft.  Scratch in /tmp/ym35/a122 (NOT committed).  rigorous* (float64) for the DFT-coefficient norms (A115 Cholesky lemma); midpoint-spectator only.  U(1)-false."""
import numpy as np, sys, os, json, math, time, resource, gc
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE)
SC = '/tmp/ym35/a122'; os.makedirs(SC, exist_ok=True); t00 = time.time(); PI = math.pi
d = 14; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444; NN = int(os.environ.get('NDFT', '12')); R = PI / 16
TS = (3 * PI / 4 + PI / 128, PI / 128)
NODES = [(3 * PI / 4 + 0j, 0j)]
for j in (0, 1):
    for m_ in range(NN):
        z = [complex(TS[0]), complex(TS[1])]; z[j] += R * np.exp(2j * PI * m_ / NN); NODES.append(tuple(z))
def conjidx(i):
    if i == 0: return 0
    j, m_ = divmod(i - 1, NN); return 1 + j * NN + (-m_) % NN
half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_'))
assert len(half) == 43 and (0, 0) in half
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]).astype(np.int64)
def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
stage = argv[1]
if stage == 'basis':
    from a116_lib import basis, S0 as S10
    C = {'00': (f'{S10}/G_00.bin', f'{S10}/n00/L.bin', 1.0), '10': (f'{S10}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 1.0), '01': (f'{S10}/G_01.bin', f'{S10}/n01/L.bin', 1.0), '11': (f'{S10}/G_11.bin', f'{S10}/n11/L.bin', 1.0)}
    E, r = basis(C); np.ascontiguousarray(E).tofile(f'{SC}/E.bin'); json.dump(dict(rank=r), open(f'{SC}/E.json', 'w')); log('basis rank', r)
elif stage == 'pass1':
    Ph = np.array([[np.exp(1j * (k[0] * z[0] + k[1] * z[1])) for k in half] for z in NODES])   # (nodes, 43)
    fo = [open(f'{SC}/A{i}.bin', 'wb') for i in range(len(NODES))]
    for key, m in zip(keys, sizes):
        hh = max(8, int(60e6 / (43 * m * 16)))
        for r0 in range(0, m, hh):
            r1 = min(m, r0 + hh); X = np.empty((43, (r1 - r0) * m), complex)
            for q, k in enumerate(half): X[q] = np.fromfile(cf(key, k), dtype=np.complex128, count=(r1 - r0) * m, offset=r0 * m * 16)
            Y = Ph @ X; del X
            for i, f in enumerate(fo): f.write(Y[i].tobytes())
            del Y
    for f in fo: f.close()
    log('pass1 done', len(NODES), 'nodes')
else:
    import scipy.sparse as sp, scipy.linalg as sl
    from common18 import Data
    S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); ph = phis_q(np.array([1.0, 0, 0.0, 0]))[0]
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = Z['Pi1']; npl = Z['Q0'].shape[1] + Z['Q1'].shape[1]; del Z
    class _D(Data):
        def __init__(self): self.Pi1 = Pi1
    dd = _D(); rem = [a for a in range(4) if a != S0i]
    E = np.fromfile(f'{SC}/E.bin').reshape(n, n); r = json.load(open(f'{SC}/E.json'))['rank']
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
    if stage == 'pass2':
        for i in [int(x) for x in argv[2:]]:
            Gr, Gi, info = node(i)
            if i == 0:
                ref = np.fromfile('/tmp/ym35/a110/G_00.bin').reshape(n, n) + np.fromfile('/tmp/ym35/a118/D_00.bin').reshape(n, n); ref = 0.5 * (ref + ref.T)
                info.update(realcheck_maxabs=float(np.abs(Gr - ref).max()), realcheck_2norm=float(np.linalg.norm(Gr - ref, 2)), ref_maxabs=float(np.abs(ref).max()), imag_maxabs_at_real=float(np.abs(Gi).max())); del ref
            Hr = E.T @ Gr @ E; del Gr; Hi = E.T @ Gi @ E; del Gi
            np.ascontiguousarray(Hr).tofile(f'{SC}/H{i}r.bin'); np.ascontiguousarray(Hi).tofile(f'{SC}/H{i}i.bin'); del Hr, Hi
            open(f'{SC}/nodes.jsonl', 'a').write(json.dumps(info) + '\n'); log('node', json.dumps(info))
    elif stage == 'dft':
        from a116_lib import cert, CST
        delta = PI / 128; s = PI / 64; out = dict(N=NN, R=R, delta=delta, rank=r, dirs={})
        for j in (0, 1):
            ids = [1 + j * NN + m_ for m_ in range(NN // 2 + 1)]; coef = {}; im = {}
            for nn_ in range(NN):
                Cr = np.zeros((n, n)); Ci = np.zeros((n, n))
                for m_ in range(NN):
                    mm = m_ if m_ <= NN // 2 else NN - m_; sg = 1.0 if m_ <= NN // 2 else -1.0
                    Hr = np.fromfile(f'{SC}/H{ids[mm]}r.bin').reshape(n, n); ph_ = np.exp(-2j * PI * nn_ * m_ / NN) / NN
                    Cr += ph_.real * Hr; Ci += ph_.imag * Hr; del Hr
                    Hi = np.fromfile(f'{SC}/H{ids[mm]}i.bin').reshape(n, n) * sg
                    Cr -= ph_.imag * Hi; Ci += ph_.real * Hi; del Hi
                im[nn_] = float(np.abs(Ci).max()); del Ci
                Cr = 0.5 * (Cr + Cr.T); b = {}
                for nm, X in (('PP', Cr[:r, :r]), ('PQ', Cr[:r, r:]), ('QQ', Cr[r:, r:])): b[nm] = cert(np.ascontiguousarray(X))[0]
                coef[nn_] = dict(cR=b, a={k: v / R ** nn_ for k, v in b.items()}, fro=float(np.linalg.norm(Cr)), imag_maxabs=im[nn_]); del Cr; gc.collect()
                log('dir', j, 'n', nn_, json.dumps(coef[nn_]))
            Ej = {B: sum(nn_ * (nn_ - 1) * coef[nn_]['a'][B] * delta ** (nn_ - 2) for nn_ in range(2, NN)) for B in ('PP', 'PQ', 'QQ')}
            Ej_half = {B: sum(nn_ * (nn_ - 1) * coef[nn_]['a'][B] * delta ** (nn_ - 2) for nn_ in range(2, NN // 2 + 1)) for B in ('PP', 'PQ', 'QQ')}
            out['dirs'][str(j)] = dict(coef=coef, E1D=Ej, E1D_n_le_N2=Ej_half, max_imag=max(im.values()))
        c1 = json.load(open(os.path.join(HERE, 'a116_c1.json')))['res']['True|0.95']; m0 = c1['m'] - 1.27e-9; L0 = c1['Lam'] - 1.27e-9
        def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
        for tag in ('E1D', 'E1D_n_le_N2'):
            e = {B: s * s / 8 * (out['dirs']['0'][tag][B] + out['dirs']['1'][tag][B]) for B in ('PP', 'PQ', 'QQ')}
            out[f'surplus_{tag}'] = dict(m=m0, Lam=L0, E=e, surplus=sur(m0, L0, e), headroom=m0 / (m0 - sur(m0, L0, e)))
        out['cholesky_stats'] = CST; out['maxrss_MiB'] = rss(); out['nodes'] = [json.loads(l) for l in open(f'{SC}/nodes.jsonl')]
        json.dump(out, open(os.path.join(HERE, 'a122_dft1d.json'), 'w'), indent=1); log('DFT', json.dumps({k: v for k, v in out.items() if k.startswith('surplus')}))
