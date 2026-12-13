"""A129 (a129_dft2d_psi.py): ONE F_b(z) evaluation per torus node -> G'_poly(z, psi_r) at the 9 equispaced psi_r = 2 pi r / 9 (exact 9-point psi-DFT of the
degree-4 trig polynomial, A128 theorem).  node evaluation = a125_dft2d.node with the psi-free part (T_b, Riesz P0, s0, F_b = poly(T_b)) computed once and staged
to /tmp/ym35/a129/F{p}.bin (~456 MB), then 9 cheap S(psi) F S(psi)^* + P_V + K-real passes (A128: ~5 s each).
Stages:
  test   : A122 node 2 (complex z): (a) direct psi = pi/2 E-projected vs /tmp/ym35/a122/H2{r,i}.bin (A122/A125 path); (b) 9-sample trig interpolation at psi = pi/2 and
           at psi = 0.37 vs direct evaluation (complex-z degree-4 check); samples kept in /tmp/ym35/a129/test for the parity stage.
  parity : U'(pi)-parity of the 9 psi-modes at the same complex node: even modes m = 0, 2, 4 must satisfy U X U^T = X, odd m = 1, 3 U X U^T = -X
           (A112 G'(psi + pi) = U'(pi) G'(psi) U'(pi)^T, extended to complex z by holomorphy).  This is the storage-halving identity of the A129 design.
  dftcheck: streaming pair-accumulated real 2D DFT vs numpy fft2 on a random Hermitian-symmetric test grid.
rigorous* (float64) checks; U(1)-false.  Scratch only under /tmp/ym35/a129 (not committed)."""
import numpy as np, sys, os, json, math, time, resource, gc
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE)
SC = '/tmp/ym35/a129'; TD = SC + '/test'; os.makedirs(TD, exist_ok=True); t00 = time.time(); PI = math.pi
d = 14; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444
PSI = [2 * PI * r / 9 for r in range(9)]
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
def ph(p): return phis_q(np.array([math.sin(p), 0, math.cos(p), 0]))[0]
def wint(p): return np.array([(1 + 2 * sum(math.cos(m * (p - q)) for m in range(1, 5))) / 9 for q in PSI])
stage = argv[1]; OUT = {}
if stage == 'dftcheck':
    rng = np.random.default_rng(7); NN = 18; m_ = 5
    def cj(p): m0, m1 = divmod(p, NN); return ((-m0) % NN) * NN + (-m1) % NN
    X = rng.normal(size=(NN, NN, m_, m_)) + 1j * rng.normal(size=(NN, NN, m_, m_))
    for p in range(NN * NN):   # impose H(conj z) = conj H(z)
        q = cj(p)
        if q > p: X[divmod(q, NN)] = X[divmod(p, NN)].conj()
        elif q == p: X[divmod(p, NN)] = X[divmod(p, NN)].real
    ref = np.fft.fft2(X, axes=(0, 1)) / NN ** 2
    acc = np.zeros((NN, NN, m_, m_)); CAN = [p for p in range(NN * NN) if p <= cj(p)]
    k0 = np.arange(NN)[:, None]; k1 = np.arange(NN)[None, :]
    for p in CAN:
        m0, m1 = divmod(p, NN); th = 2 * PI * (k0 * m0 + k1 * m1) / NN; Xr = X[m0, m1].real; Xi = X[m0, m1].imag; f = 1.0 if cj(p) == p else 2.0
        acc += f * (np.cos(th)[:, :, None, None] * Xr + np.sin(th)[:, :, None, None] * Xi) / NN ** 2
    OUT = dict(stream_vs_fft2_maxabs=float(np.abs(acc - ref.real).max()), ref_imag_max=float(np.abs(ref.imag).max()), ref_absmax=float(np.abs(ref).max()), n_canonical=len(CAN))
    print(json.dumps(OUT)); json.dump(OUT, open(os.path.join(HERE, 'a129_dftcheck.json'), 'w'), indent=1); sys.exit()
if stage == 'parity':
    from a114_lib import kop, u_left
    u, fi = u_left(PI); U, kb = kop(u); del u; gc.collect(); log('U(pi) built', fi, kb)
    OUT['U_orth_defect'] = float(np.abs(U @ U.T - np.eye(n)).max()); OUT['U_involution_defect'] = float(np.abs(U @ U - np.eye(n)).max())
    names = ['A0', 'cos1', 'cos2', 'cos3', 'cos4', 'sin1', 'sin2', 'sin3', 'sin4']; par = [1, -1, 1, -1, 1, -1, 1, -1, 1]
    for k, nm in enumerate(names):
        m = int(nm[-1]) if nm != 'A0' else 0
        cw = [(1 / 9 if m == 0 else 2 / 9) * (1.0 if m == 0 else (math.cos(m * q) if nm.startswith('cos') else math.sin(m * q))) for q in PSI]
        for ri in 'ri':
            X = np.zeros((n, n))
            for r in range(9): X += cw[r] * np.fromfile(f'{TD}/G{r}{ri}.bin').reshape(n, n)
            Y = U @ X @ U.T; OUT[f'{nm}_{ri}'] = dict(fro=float(np.linalg.norm(X)), parity_defect=float(np.linalg.norm(Y - par[k] * X)), wrong_parity_part=float(np.linalg.norm(Y + par[k] * X) / 2))
            del X, Y; gc.collect(); log(nm, ri, json.dumps(OUT[f'{nm}_{ri}']))
    w, V = np.linalg.eigh(U); OUT['n_plus'] = int((w > 0).sum()); OUT['n_minus'] = int((w < 0).sum()); OUT['eig_dev_from_pm1'] = float(np.abs(np.abs(w) - 1).max())
    OUT['maxrss_MiB'] = rss(); json.dump(OUT, open(os.path.join(HERE, 'a129_parity.json'), 'w'), indent=1); log('PARITY', json.dumps({k: v for k, v in OUT.items() if not isinstance(v, dict)})); sys.exit()
# ---- stage test: A122 node 2 ----
a = [json.loads(l) for l in open('/tmp/ym35/a122/nodes.jsonl')]; z2 = [x for x in a if x['node'] == 2][-1]['z']; z = (complex(*z2[0]), complex(*z2[1]))
POINTS = {0: z, 1: (z[0].conjugate(), z[1].conjugate())}
def conjidx(p): return 1 - p
half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_'))
assert len(half) == 43 and (0, 0) in half
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]).astype(np.int64)
def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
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
S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = Z['Pi1']; npl = Z['Q0'].shape[1] + Z['Q1'].shape[1]; del Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1
dd = _D(); rem = [a_ for a_ in range(4) if a_ != S0i]
def ldA(i, b): return np.fromfile(f'{SC}/A{i}.bin', dtype=np.complex128, count=sizes[b] ** 2, offset=int(off[b]) * 16).reshape(sizes[b], sizes[b])
def T_of(i, b):
    key = keys[b]; T0 = np.fromfile(cf(key, (0, 0)), dtype=np.complex128).reshape(sizes[b], sizes[b])
    T = ldA(i, b); T += ldA(conjidx(i), b).conj().T; T -= T0.conj().T; return T
def pw7(T): T2 = T @ T; T4 = T2 @ T2; T6 = T4 @ T2; del T2, T4; return T6 @ T
def fstage(i):
    """psi-free part, once per node: F_b(z) for all 145 blocks -> SC/F{i}.bin (same layout as A-files)."""
    b0 = keys.index((0, 0)); T = T_of(i, b0); w, vl, vr = sl.eig(T, left=True, right=True); j0 = int(np.argmax(w.real)); lam0 = w[j0]
    oth = np.delete(w, j0); v = vr[:, j0]; u = vl[:, j0]; P0 = np.outer(v, u.conj()) / (u.conj() @ v); del vl, vr
    s0 = lam0 ** 7; per = dict(lam0=[lam0.real, lam0.imag], gap_to_rest=float(np.min(np.abs(oth - lam0))), max_abs_other=float(np.max(np.abs(oth))), resid=float(np.linalg.norm(T @ v - lam0 * v)))
    F0 = (c + 1) * P0 - pw7(T) / s0; per['proj_idem_err'] = float(np.abs(P0 @ P0 - P0).max()); del T, P0
    with open(f'{SC}/F{i}.bin', 'wb') as fo:
        for b, key in enumerate(keys):
            F = F0 if b == b0 else -pw7(T_of(i, b)) / s0
            fo.write(np.ascontiguousarray(F).tobytes()); del F
    del F0; gc.collect(); return per, s0
def gpsi(i, psi):
    """G'_poly(z_i, psi) (K-real basis) from the staged F_b: exactly a125_dft2d.node's contraction with ph(psi) in place of ph(pi/2)."""
    p_ = ph(psi); M = np.zeros((n, n), complex)
    for b, key in enumerate(keys):
        F = np.fromfile(f'{SC}/F{i}.bin', dtype=np.complex128, count=sizes[b] ** 2, offset=int(off[b]) * 16).reshape(sizes[b], sizes[b])
        I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I] * p_[ix[S0i]]
        u_, inv = np.unique(row, return_inverse=True); Sr = sp.csr_matrix((y, (inv, np.arange(len(I)))), shape=(len(u_), len(I)))
        W = Sr @ F; del F; Mr_ = (Sr @ (W.conj().T)).conj().T; del W
        M[np.ix_(u_, u_)] += Mr_; del Mr_
    M[np.diag_indices(n)] -= tau / n
    Pr = dd.PVfull(np.ascontiguousarray(M.real)); A = Q.T @ (Pr @ Q); del Pr
    Pi = dd.PVfull(np.ascontiguousarray(M.imag)); del M; B = Q.T @ (Pi @ Q); del Pi; gc.collect()
    Gr = np.empty((n, n)); Gi = np.empty((n, n))
    Gr[:npl, :npl] = A[:npl, :npl]; Gr[npl:, npl:] = A[npl:, npl:]; Gr[:npl, npl:] = -B[:npl, npl:]; Gr[npl:, :npl] = B[npl:, :npl]
    Gi[:npl, :npl] = B[:npl, :npl]; Gi[npl:, npl:] = B[npl:, npl:]; Gi[:npl, npl:] = A[:npl, npl:]; Gi[npl:, :npl] = -A[npl:, :npl]; del A, B
    return 0.5 * (Gr + Gr.T), 0.5 * (Gi + Gi.T)
pass1([0, 1]); tF = time.time(); per, s0 = fstage(0); OUT['perron'] = per; OUT['fstage_s'] = time.time() - tF; log('F staged', json.dumps(per))
for p in [0, 1]: os.remove(f'{SC}/A{p}.bin')
tp = time.time()
for r, q in enumerate(PSI):
    Gr, Gi = gpsi(0, q); Gr.tofile(f'{TD}/G{r}r.bin'); Gi.tofile(f'{TD}/G{r}i.bin'); del Gr, Gi; gc.collect()
OUT['per_psi_s'] = (time.time() - tp) / 9; log('9 psi samples done')
def interp(p, ri):
    w = wint(p); X = np.zeros((n, n))
    for r in range(9): X += w[r] * np.fromfile(f'{TD}/G{r}{ri}.bin').reshape(n, n)
    return X
E = np.fromfile('/tmp/ym35/a122/E.bin').reshape(n, n)
Gr, Gi = gpsi(0, PI / 2); Hr = E.T @ Gr @ E; Hi = E.T @ Gi @ E
Rr = np.fromfile('/tmp/ym35/a122/H2r.bin').reshape(n, n); Ri = np.fromfile('/tmp/ym35/a122/H2i.bin').reshape(n, n)
OUT['direct_pi2_vs_A122'] = dict(r=float(np.abs(Hr - Rr).max()), i=float(np.abs(Hi - Ri).max()), ref_r=float(np.abs(Rr).max()), ref_i=float(np.abs(Ri).max())); del Hr, Hi, Rr, Ri, E; gc.collect()
for nm, p in (('pi2', PI / 2), ('0.37', 0.37)):
    if nm != 'pi2': Gr, Gi = gpsi(0, p)
    Xr = interp(p, 'r'); Xi = interp(p, 'i')
    OUT[f'interp9_vs_direct_{nm}'] = dict(r=float(np.abs(Xr - Gr).max()), i=float(np.abs(Xi - Gi).max()), absmax_r=float(np.abs(Gr).max()), absmax_i=float(np.abs(Gi).max()))
    del Xr, Xi, Gr, Gi; gc.collect()
OUT['F_file_MB'] = os.path.getsize(f'{SC}/F0.bin') / 1e6; os.remove(f'{SC}/F0.bin'); OUT['maxrss_MiB'] = rss()
json.dump(OUT, open(os.path.join(HERE, 'a129_test.json'), 'w'), indent=1); log('TEST', json.dumps(OUT))
