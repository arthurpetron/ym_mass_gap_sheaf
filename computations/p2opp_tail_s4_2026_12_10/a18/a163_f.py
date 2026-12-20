"""A163 (a163_f.py): streaming version of a162_f.py (same Fourier definition, same checks) that never stores the 32 samples:
Gt(pi/2 + d) = A_0 + sum_{k<=8} (A_k cos 2kd + B_k sin 2kd), d_j = j pi/32, NF = 32; row blocks of 64; coefficients to env FD.
alias tail k = 9..16, off-grid reconstruction at d = 0.123.  Also writes Gt at the layer endpoints dl = j pi/16 (j = 0,1,2,4,6,8) to FD/Gt_j.bin
if env SAVEGT=1 (these are the transported corner matrices used later).  KD = build25 psi-cache dir.  U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import *
import json, time, resource
t00 = time.time(); NF = 32; FD = os.environ['FD']; os.makedirs(FD, exist_ok=True); D = os.environ['KD']; o = {}
BS = 64; NB = (n + BS - 1) // BS
# running DFT accumulators (complex128) held in RAM for a group of KG frequencies at a time (disk kept lean: no sample files,
# no accumulator files); the 32 samples are recomputed once per frequency group.
KG = int(os.environ.get('KG', '3')); full = np.zeros(NF // 2 + 1); outs = {}
for k in range(9):
    outs[('A', k)] = open(f'{FD}/A{k}.bin', 'wb'); outs[('B', k)] = open(f'{FD}/B{k}.bin', 'wb')
for k0 in range(0, NF // 2 + 1, KG):
  ks = list(range(k0, min(NF // 2 + 1, k0 + KG)))
  acc = [np.zeros((min(BS, n - b * BS), n), dtype=np.complex128) for b in range(NB)]
  ACC = {k: [a.copy() for a in acc] for k in ks}; del acc
  for j in range(NF):
    S = Gt(D, j * PI / NF)
    for k in ks:
        tw = np.exp(-2j * np.pi * k * j / NF)
        for b in range(NB): ACC[k][b] += tw * S[b * BS:(b + 1) * BS]
    del S; gc.collect()
    print('group', k0, 'sample', j, round(time.time() - t00, 1), mem(), flush=True)
  for b in range(NB):
    for k in ks:
        F = ACC[k][b] / NF
        a = (1.0 if k in (0, NF // 2) else 2.0) * F.real; bb = -2.0 * F.imag if 0 < k < NF // 2 else np.zeros_like(a)
        full[k] += float((a ** 2).sum() + (bb ** 2).sum())
        if k <= 8: outs[('A', k)].write(np.ascontiguousarray(a).tobytes()); outs[('B', k)].write(np.ascontiguousarray(bb).tobytes())
  del ACC; gc.collect()
for f_ in outs.values(): f_.close()
o['coef_fro'] = {k: math.sqrt(full[k]) for k in range(NF // 2 + 1)}; o['alias_tail_fro_k9_16'] = math.sqrt(sum(full[9:]))
def rd(p, r0, r1): return np.fromfile(p, dtype=np.float64, count=(r1 - r0) * n, offset=r0 * n * 8).reshape(r1 - r0, n)
dl = 0.123; T = Gt(D, dl); e = 0.0
for r0 in range(0, n, 256):
    r1 = min(n, r0 + 256); R = np.zeros((r1 - r0, n))
    for k in range(9):
        R += math.cos(2 * k * dl) * rd(f'{FD}/A{k}.bin', r0, r1)
        if k: R += math.sin(2 * k * dl) * rd(f'{FD}/B{k}.bin', r0, r1)
    e = max(e, float(np.abs(R - T[r0:r1]).max()))
o['offgrid_recon_maxabs'] = e; o['offgrid_recon_rel'] = e / float(np.abs(T).max()); del T
if os.environ.get('SAVEGT') == '1':
    o['Gt_layer_endpoints'] = {}
    for j in (0, 1, 2, 4, 6, 8):
        T = Gt(D, j * PI / 16); sv(f'{FD}/Gt_{j}.bin', T); o['Gt_layer_endpoints'][j] = dict(maxabs=float(np.abs(T).max()), trace=float(np.trace(T)))
        if j == 0:
            R = np.zeros((n, n))
            for k in range(9): R += ld(f'{FD}/A{k}.bin')
            o['Gt0_vs_sum_Ak_maxabs'] = float(np.abs(R - T).max()); del R
        del T; gc.collect()
ru = resource.getrusage(resource.RUSAGE_SELF); o.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
o['KD'] = D; o['FD'] = FD
json.dump(o, open(os.path.join(HERE, os.environ['OUTJ']), 'w'), indent=1); print('DONE', json.dumps(o)[:800], flush=True)
