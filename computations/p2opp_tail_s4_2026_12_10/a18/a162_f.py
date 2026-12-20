"""A162 (a162_f.py): a156_f21.py with KD, FD, OUTJ from env; nothing else changed.  U(1)-false."""
"""A156 (a156_f21.py; a114_f11.py re-pointed, nothing else changed): exact Fourier expansion of the transported family at (3pi/4 + pi/32, pi/64) (A113 build k21), as a113_prep.fourier:
Gt(pi/2 + d) = A_0 + sum_{k<=8} (A_k cos 2kd + B_k sin 2kd) from 32 samples d_j = j pi/32 (period pi, trig degree <= 16 => no aliasing); coefficients to /tmp/ym35/a156/F21 (scratch);
alias tail k = 9..16 (should be rounding level), off-grid reconstruction check at d = 0.123.  U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import *
import json, time, resource
t00 = time.time(); NF = 32; FD = os.environ['FD']; os.makedirs(FD, exist_ok=True); D = os.environ['KD']; o = {}
for j in range(NF):
    if os.path.exists(f'{FD}/s{j}.bin') and os.path.getsize(f'{FD}/s{j}.bin') == n * n * 8: continue
    sv(f'{FD}/s{j}.bin', Gt(D, j * PI / NF)); gc.collect()
print('samples', time.time() - t00, mem(), flush=True)
def rd(p, r0, r1): return np.fromfile(p, dtype=np.float64, count=(r1 - r0) * n, offset=r0 * n * 8).reshape(r1 - r0, n)
fa = [open(f'{FD}/A{k}.bin', 'wb') for k in range(9)]; fb = [open(f'{FD}/B{k}.bin', 'wb') for k in range(9)]; full = np.zeros(NF // 2 + 1)
for r0 in range(0, n, 64):
    r1 = min(n, r0 + 64); X = np.stack([rd(f'{FD}/s{j}.bin', r0, r1) for j in range(NF)], 0); F = np.fft.rfft(X, axis=0) / NF; del X
    for k in range(NF // 2 + 1):
        a = (1.0 if k in (0, NF // 2) else 2.0) * F[k].real; b = -2.0 * F[k].imag if 0 < k < NF // 2 else np.zeros_like(a); full[k] += float((a ** 2).sum() + (b ** 2).sum())
        if k <= 8: fa[k].write(np.ascontiguousarray(a).tobytes()); fb[k].write(np.ascontiguousarray(b).tobytes())
    del F
for f_ in fa + fb: f_.close()
o['coef_fro'] = {k: math.sqrt(full[k]) for k in range(NF // 2 + 1)}; o['alias_tail_fro_k9_16'] = math.sqrt(sum(full[9:]))
dl = 0.123; T = Gt(D, dl); e = 0.0
for r0 in range(0, n, 256):
    r1 = min(n, r0 + 256); R = np.zeros((r1 - r0, n))
    for k in range(9):
        R += math.cos(2 * k * dl) * rd(f'{FD}/A{k}.bin', r0, r1)
        if k: R += math.sin(2 * k * dl) * rd(f'{FD}/B{k}.bin', r0, r1)
    e = max(e, float(np.abs(R - T[r0:r1]).max()))
o['offgrid_recon_maxabs'] = e; o['offgrid_recon_rel'] = e / float(np.abs(T).max()); del T
for j in range(NF): os.remove(f'{FD}/s{j}.bin')
ru = resource.getrusage(resource.RUSAGE_SELF); o.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
o['KD'] = D; o['FD'] = FD
json.dump(o, open(os.path.join(HERE, os.environ['OUTJ']), 'w'), indent=1); print('DONE', json.dumps(o)[:600], flush=True)
