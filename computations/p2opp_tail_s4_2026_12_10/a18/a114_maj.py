"""A114 (a114_maj.py): t0-variation of the rigorous* psi-curvature majorant.  Rebuilds B1's common basis E (A113 cell: 6 corners, weights 2,2,1,1,1,1, P = span{w < 5e-5}, r = 1779 expected)
and evaluates, IN THE SAME BASIS, the blockwise majorants of d_psi^2 Gt on psi in [pi/2, pi/2 + pi/16] (DC = H = pi/32) from the exact Fourier coefficients at
t0 = 3pi/4 (a113/F01; must reproduce A113: PP 1.68e-5, PQ 4.79e-5, QQ 2.18e-4) and at t0 = 3pi/4 + pi/64 (a114/F11); also the global (whole-circle) CS majorants.
Lanczos block norms (eigsh/svds tol 1e-10) and Frobenius upper bounds.  U(1)-false."""
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; PI = math.pi; t00 = time.time(); S = '/tmp/ym35/a113'; S0 = '/tmp/ym35/a110'; S2 = '/tmp/ym35/a112'; p16 = f'{PI / 16:+.6f}'
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def nrm(M):
    if M.shape[0] == M.shape[1]: return float(abs(ssl.eigsh(M, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    return float(ssl.svds(M, k=1, tol=1e-10, return_singular_vectors=False)[0])
C = [(f'{S0}/G_00.bin', f'{S0}/n00/L.bin', 2.0), (f'{S0}/G_10.bin', f'{S0}/n10/L.bin', 2.0), (f'{S0}/G_01.bin', f'{S0}/n01/L.bin', 1.0), (f'{S2}/Gt01_{p16}.bin', f'{S2}/np/L.bin', 1.0),
     (f'{S0}/G_11.bin', f'{S0}/n11/L.bin', 1.0), (f'{S}/Gt11_{p16}.bin', f'{S}/n11p/L.bin', 1.0)]
Ab = np.zeros((n, n))
for g, l, wt in C: L = ld(l); Ab += (wt / 8.0) * (ld(g) + 0.5 * (L + L.T)); del L; gc.collect()
w, E = sl.eigh(Ab, check_finite=False); del Ab; gc.collect(); r = int(np.sum(w < 5e-5)); out = dict(rank=r); print('rank', r, time.time() - t00, flush=True)
DC = PI / 32; H = PI / 32
def bl(X, fro): f_ = (lambda Y: float(np.linalg.norm(Y))) if fro else nrm; return dict(full=f_(X), PP=f_(X[:r, :r]), PQ=f_(X[:r, r:]), QQ=f_(X[r:, r:]))
for tag, FD in (('t0=3pi/4 (F01)', '/tmp/ym35/a113/F01'), ('t0=3pi/4+pi/64 (F11)', '/tmp/ym35/a114/F11')):
    TA = {False: {}, True: {}}; rot = {False: {}, True: {}}; D2 = np.zeros((n, n))
    for k in range(1, 9):
        A_ = ld(f'{FD}/A{k}.bin'); A_ = E.T @ (0.5 * (A_ + A_.T)) @ E; B_ = ld(f'{FD}/B{k}.bin'); B_ = E.T @ (0.5 * (B_ + B_.T)) @ E; c_, s_ = math.cos(2 * k * DC), math.sin(2 * k * DC)
        D2 -= (2 * k) ** 2 * (c_ * A_ + s_ * B_)
        for fro in (False, True): TA[fro][k] = (bl(A_, fro), bl(B_, fro)); rot[fro][k] = (bl(c_ * A_ + s_ * B_, fro), bl(-s_ * A_ + c_ * B_, fro))
        del A_, B_; gc.collect()
    d2 = {fro: bl(D2, fro) for fro in (False, True)}; del D2; gc.collect(); o = {}
    for fro in (False, True):
        mm = {}
        for b in ('full', 'PP', 'PQ', 'QQ'):
            a = {k: TA[fro][k][0][b] for k in TA[fro]}; bb = {k: TA[fro][k][1][b] for k in TA[fro]}
            g = sum((2 * k) ** 2 * math.hypot(a[k], bb[k]) for k in a)
            lr = sum((2 * k) ** 2 * min(math.hypot(rot[fro][k][0][b], rot[fro][k][1][b]), rot[fro][k][0][b] + rot[fro][k][1][b] * math.sin(min(2 * k * H, PI / 2))) for k in a)
            lt = d2[fro][b] + H * sum((2 * k) ** 3 * math.hypot(a[k], bb[k]) for k in a)
            mm[b] = dict(global_CS=g, local_rot=lr, local_taylor=lt, use=min(g, lr, lt), d2_center=d2[fro][b])
        o['frobenius' if fro else 'lanczos'] = mm
    out[tag] = o; print(tag, json.dumps({k: v['use'] for k, v in o['lanczos'].items()}), time.time() - t00, mem(), flush=True)
a, b = out['t0=3pi/4 (F01)']['lanczos'], out['t0=3pi/4+pi/64 (F11)']['lanczos']
out['ratio_F11_over_F01'] = {k: dict(use=b[k]['use'] / a[k]['use'], global_CS=b[k]['global_CS'] / a[k]['global_CS']) for k in a}
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, 'a114_maj.json'), 'w'), indent=1); print('DONE', json.dumps(out['ratio_F11_over_F01']), flush=True)
