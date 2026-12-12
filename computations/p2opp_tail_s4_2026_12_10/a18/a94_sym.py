import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl, scipy.fft as sfft
C0c = 0.715; pi = math.pi; N = 304; t00 = time.time(); STG = '/tmp/ym35/a88/B00.tmp'; FOUR = '/tmp/ym35/a87/four'
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]
GD = []  # D4 elements acting on b00: (f, pl, sg) with A_{f q} = W A_q W^T, W[pl[i], i] = sg[i]
for gi, (p, e, f) in enumerate(GL):
    b, pl, sg = BM[gi][b00]; assert b == b00; GD.append((f, np.asarray(pl), np.asarray(sg, float)))

"""A94 Goal 1 (a94_sym.py): matrix-level 16-fold symmetry of Z00 on T^2 (U(1)-false).
CLAIM (proved, algebra): T_00(x) = sum_q e^{iq.x} A_q with A_{f(q)} = W_f A_q W_f^T (A56 images, b00 -> b00, W_f real signed permutation) and every q has q0+q1 even (A77).
Hence T(f(x)) = W_f T(x) W_f^T [reindex q -> f(q), f orthogonal] and T(x + (pi,pi)) = T(x); Z00 = (1+c)P0 - (T/l0)^7 is a spectral function of T, so
Z00(f(x) + s(pi,pi)) = W_f Z00(x) W_f^T for all 16 group elements (no transpose, no complex conjugation: real orthogonal congruence).
Consequences (proved): DFT coefficients Zhat_{f k}[pl a, pl b] = sg_a sg_b Zhat_k[a,b]; Zhat_k = 0 unless k0+k1 even; ||Zhat_{fk}||_F = ||Zhat_k||_F,
and every unitarily-invariant functional (||.||_F, ||.||_op, the M00 = ||W||^2 ||Z00||_F functional of the Bernstein-strip lemma) is invariant."""
HL = harm_list(b00)
def Tof(x):
    """direct 85-image harmonic sum (A61/A74 reference path; staging file not needed)"""
    T = np.zeros((m, m), complex)
    for q, r_, gi in HL: T += np.exp(1j * (q[0] * x[0] + q[1] * x[1])) * image(gi, r_, b00)
    return 0.5 * (T + T.conj().T)
def Zof(x):
    w, V = sl.eigh(Tof(x), check_finite=False); s = -(w / w[-1]) ** 7; s[-1] = C0c
    return (V * s) @ V.conj().T, w
x = (0.73, 0.41); Z0, w0 = Zof(x); nZ = float(np.abs(Z0).max()); F0 = float(np.linalg.norm(Z0)); log('base', F0)
rows = []
for gi, (f, pl, sg) in enumerate(GD):
    W = np.zeros((m, m)); W[pl, np.arange(m)] = sg
    WZW = W @ Z0 @ W.T
    for sh in (0, 1):
        fx = f(x); y = (fx[0] + sh * pi, fx[1] + sh * pi)
        Zg, wg = Zof(y)
        rows.append(dict(g=gi, f_of_e=list(f((1, 2))), shift=sh, y=list(y), maxabs_rel=float(np.abs(Zg - WZW).max() / nZ), frob_rel=float(np.linalg.norm(Zg - WZW) / F0),
            dF=abs(float(np.linalg.norm(Zg)) - F0), dspec_T=float(np.abs(wg - w0).max()), W_orth=float(np.abs(W @ W.T - np.eye(m)).max()),
            transpose_variant_rel=float(np.abs(Zg - W @ Z0.T @ W.T).max() / nZ), conj_variant_rel=float(np.abs(Zg - W @ Z0.conj() @ W.T).max() / nZ)))
        log('SYM', json.dumps(rows[-1]))
# grid-level: images of the Delta_2D grid cover Z_N^2
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]
cnt = np.zeros((N, N), int)
for (j, k) in ALL:
    for f, pl, sg in GD:
        a, b = f((j, k))
        for sh in (0, N // 2): cnt[(a + sh) % N, (b + sh) % N] += 1
out = dict(label='symmetry algebra proved; numerics rigorous* (float) at x=(0.73,0.41); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', x=list(x), m=m, n_elems=len(rows),
    max_maxabs_rel=max(r['maxabs_rel'] for r in rows), max_frob_rel=max(r['frob_rel'] for r in rows), max_dF=max(r['dF'] for r in rows), max_dspec=max(r['dspec_T'] for r in rows),
    min_transpose_variant=min(r['transpose_variant_rel'] for r in rows if r['g'] or r['shift']), min_conj_variant=min(r['conj_variant_rel'] for r in rows if r['g'] or r['shift']),
    grid_points_Delta=len(ALL), grid_torus_covered=int((cnt > 0).sum()), grid_torus_total=N * N, grid_max_mult=int(cnt.max()), rows=rows,
    maxrss_MiB=rss(), wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a94_sym.json'), 'w'), indent=1); log('OUT', json.dumps({k: v for k, v in out.items() if k != 'rows'}))
