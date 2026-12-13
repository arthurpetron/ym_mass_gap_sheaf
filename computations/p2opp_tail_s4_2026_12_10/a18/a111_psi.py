"""A111 (a111_psi.py): psi-fibre check at the off-edge corner (3pi/4, pi/64) with its FIXED psi = pi/2 witness L (A110, /tmp/ym35/a110/n01/L.bin).
G'(psi) = sym(sum_k w_k(psi) C_k) from a fresh build25 at (3pi/4, pi/64) (env DATA25 = /tmp/ym35/a111/k01, BTAG = a111_01; Fourier m <= 4 in psi, aliasing recorded in build25_a111_01.json).
Consistency: Gp(pi/2) vs the A110 G_01.bin.  Scan psi_j = j pi/16, j = 0..31 (full period): lmin(G'(psi_j) + L) (subset eigh, bottom 1) and full eigvalsh at the worst psi.
NUMERIC scan (rigorous* float64 per sample point; not a psi-continuum certificate).  U(1)-false."""
import numpy as np, scipy.linalg as sl, os, sys, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common25 as c25
n = c25.n; t00 = time.time()
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
L = ld('/tmp/ym35/a110/n01/L.bin'); L = 0.5 * (L + L.T); out = dict(point=[3 * math.pi / 4, math.pi / 64], witness='/tmp/ym35/a110/n01/L.bin (psi = pi/2)')
G = c25.Gp(np.pi / 2); G = 0.5 * (G + G.T); out['consistency_maxabs_vs_a110_G01'] = float(np.abs(G - ld('/tmp/ym35/a110/G_01.bin')).max()); del G
sc = []
for j in range(32):
    p = j * np.pi / 16; G = c25.Gp(p); S = 0.5 * (G + G.T) + L; del G
    e = float(sl.eigh(S, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0]); del S; gc.collect(); sc.append(dict(j=j, psi=p, lmin=e)); print(j, e, flush=True)
out['scan'] = sc; wj = min(sc, key=lambda d: d['lmin']); out['worst'] = wj
G = c25.Gp(wj['psi']); S = 0.5 * (G + G.T) + L; del G; out['worst_full_eigvalsh_lmin'] = float(np.linalg.eigvalsh(S)[0]); del S
out['n_negative'] = sum(1 for d in sc if d['lmin'] <= 0); out['psi_negative'] = [d['psi'] for d in sc if d['lmin'] <= 0]
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a111_psi.json'), 'w'), indent=1); print('DONE', json.dumps({k: out[k] for k in ('consistency_maxabs_vs_a110_G01', 'worst', 'worst_full_eigvalsh_lmin', 'n_negative')}))
