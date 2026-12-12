"""A62 vertex pass: exact T_ex(t) blocks at the vertices of the h = pi/NG square mesh covering Delta (assembled from all 85 A61 harmonics via
T_b = S + S^dagger, S = A_00/2 + sum_{q in half-plane} A_q e^{i q.t} (A_{-q} = A_q^dagger)).  Per vertex v and mesh block b:
 * lambda_min(T_b(v)) > -EPS certified by LAPACK zpotrf of T_b + EPS I (fallback eigvalsh);
 * Perron block b0=(0,0): top-2 eigenpairs (evr), Perron vector v0(v);
 * competitor blocks (sup bound >= CMP): lambda_max(T_b(v)) < lambda_0(v) - G via zpotrf of (lambda_0 - G) I - T_b, ladder G (fallback eigvalsh).
Pass 2: c_j(q) = v0_j^dagger A_q[b0] v0_j for every vertex j and every q (Rayleigh trig polynomials r_j(t) = v0_j^dagger T_b0(t) v0_j <= lambda_0(t)).
rigorous* (float).  -> a62_vertices.json, /tmp/ym35/a62/rayleigh.npz"""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__)))
from a62_common import *
import scipy.linalg as sl
from scipy.linalg.lapack import zpotrf
NG = int(os.environ.get('NG', '22')); EPS = 1e-4; CMP = float(os.environ.get('CMP', '0.9')); h = np.pi / NG
LAD = 'bisect G in (0, 1.2]: 0.6 -> +-0.3 -> +-0.15 -> +-0.075, then G=0, else eigh'
cells = [(i, j) for i in range(NG) for j in range(NG) if j <= i and i + j <= NG - 1]
V = sorted({(i + a, j + b) for i, j in cells for a in (0, 1) for b in (0, 1)}); NV = len(V); tv = np.array(V, float) * h
B = json.load(open(os.path.join(HERE, 'a62_blocks.json')))['blocks']
mesh = [x['b'] for x in B if x['lmin_lb_analytic'] < -0.03 or x['sup_norm'] >= CMP]
b0 = keys.index((0, 0)); mesh = [b0] + [b for b in sorted(mesh, key=lambda b: -sizes[b]) if b != b0]
HALF = [(0, 0)] + [(q0, q1) for q0 in range(-6, 7) for q1 in range(-6, 7) if (q0 - q1) % 2 == 0 and (q0 > 0 or (q0 == 0 and q1 > 0))]
assert len(HALF) == 43
print('NG', NG, 'cells', len(cells), 'vertices', NV, 'mesh blocks', len(mesh), flush=True)
HF = '/tmp/ym35/a62/H.bin'
def build_half(b):
    m = sizes[b]; img = {qq: (r, gi) for qq, r, gi in harm_list(b)}; f = open(HF, 'wb')
    for qi, q in enumerate(HALF):
        r, gi = img[q]; A = image(gi, r, b)
        if q == (0, 0): A = 0.25 * (A + A.conj().T)   # S gets A00/2
        f.write(np.ascontiguousarray(A).tobytes()); del A
    f.close()
def assemble(b, vidx):
    m = sizes[b]; P = len(vidx); Ph = np.exp(1j * (tv[vidx] @ np.array(HALF, float).T))   # P x 43
    T = np.empty((P, m, m), complex); rows = max(8, int(80e6 / (43 * m * 16))); f = open(HF, 'rb')
    for r0 in range(0, m, rows):
        r1 = min(m, r0 + rows); Hc = np.empty((43, r1 - r0, m), complex)
        for qi in range(43): f.seek((qi * m * m + r0 * m) * 16); Hc[qi] = np.frombuffer(f.read((r1 - r0) * m * 16), complex).reshape(r1 - r0, m)
        T[:, r0:r1, :] = (Ph @ Hc.reshape(43, -1)).reshape(P, r1 - r0, m); del Hc
    f.close()
    for p in range(P): T[p] = T[p] + T[p].conj().T
    return T
res = {b: dict(lmin_ok=[None] * NV, lmin_eig=[None] * NV, lmax_U=[None] * NV) for b in mesh}
lam0 = np.zeros(NV); lam1 = np.zeros(NV); V0 = np.zeros((sizes[b0], NV), complex); nchol = nfall = 0
for bi, b in enumerate(mesh):
    m = sizes[b]; build_half(b); P = max(1, min(48, int(300e6 / (16 * m * m)))); I = np.eye(m)
    cmp_ = b != b0 and B[b]['sup_norm'] >= CMP
    for s0 in range(0, NV, P):
        vidx = list(range(s0, min(NV, s0 + P))); T = assemble(b, vidx)
        for p, v in enumerate(vidx):
            M = T[p]
            if b == b0:
                w, U = sl.eigh(M, subset_by_index=[m - 2, m - 1], driver='evr', check_finite=False); lam0[v] = w[1]; lam1[v] = w[0]; V0[:, v] = U[:, 1]
            c, info = zpotrf(M + EPS * I, lower=1, clean=0); nchol += 1
            if info == 0: res[b]['lmin_ok'][v] = True
            else: res[b]['lmin_ok'][v] = False; res[b]['lmin_eig'][v] = float(np.linalg.eigvalsh(M)[0]); nfall += 1
            if cmp_:
                U_ = None; Gp = None; G = 0.6; st = 0.3
                for _k in range(4):
                    c, info = zpotrf((lam0[v] - G) * I - M, lower=1, clean=0); nchol += 1
                    if info == 0: Gp = G if Gp is None else max(Gp, G); G += st
                    else: G -= st
                    st /= 2
                if Gp is None:
                    c, info = zpotrf(lam0[v] * I - M, lower=1, clean=0); nchol += 1
                    if info == 0: Gp = 0.0
                if Gp is not None: U_ = lam0[v] - Gp
                if U_ is None: U_ = float(sl.eigh(M, eigvals_only=True, subset_by_index=[m - 1, m - 1], check_finite=False)[0]) + 1e-12; nfall += 1
                res[b]['lmax_U'][v] = U_
            del c
        del T
    print('blk', bi, b, keys[b], m, 'cmp', cmp_, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'nchol', nchol, 'fallback', nfall, flush=True)
# pass 2: Rayleigh coefficients for b0
build_half(b0); m = sizes[b0]; C = np.zeros((NV, 43), complex); f = open(HF, 'rb')
for qi in range(43):
    f.seek(qi * m * m * 16); A = np.frombuffer(f.read(m * m * 16), complex).reshape(m, m); C[:, qi] = np.einsum('iv,iv->v', V0.conj(), A @ V0)
f.close()
np.savez('/tmp/ym35/a62/rayleigh.npz', C=C, HALF=np.array(HALF), tv=tv)
# sanity: r_j(t_j) = lambda_0(j)
rj = np.array([2 * np.real(C[j] @ np.exp(1j * (np.array(HALF, float) @ tv[j]))) for j in range(NV)]); print('rayleigh self-check max', float(np.abs(rj - lam0).max()), flush=True)
r_ = resource.getrusage(resource.RUSAGE_SELF)
out = dict(NG=NG, h=h, EPS=EPS, CMP=CMP, LAD=LAD, cells=cells, vertices=V, mesh_blocks=mesh, b0=b0, lam0=lam0.tolist(), lam1=lam1.tolist(),
           res={str(b): v for b, v in res.items()}, nchol=nchol, nfallback=nfall, rayleigh_selfcheck=float(np.abs(rj - lam0).max()),
           cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a62_vertices.json'), 'w')); print('DONE wall', time.time() - t00, flush=True)
