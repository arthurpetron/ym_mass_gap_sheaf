"""A43 prep (strictly serial, NUMERIC setup): node matrices A = G'(t0, 0) + L (certified A41/A42 witnesses; even nodes 0, pi/8 use the A42 top-up when better)
and finite-difference second-derivative matrices D2 = (G'_{+} - 2 G'_0 + G'_{-}) / h^2 at h = pi/8 (k = 1..7) and h = pi/16 (j = 1..9), written as raw float64 to
/tmp/ym35/a43 (scratch, NOT committed).  Records full-eigvalsh lmin(A) (rigorous* float, re-check) and ||D2||_op (numeric).  -> prep43.json"""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, res
SCR = '/tmp/ym35'; OUT = f'{SCR}/a43'; os.makedirs(OUT, exist_ok=True); t00 = time.time()
GK8 = {0: f'{SCR}/G0.bin', 1: f'{SCR}/grid8/G1.bin', 2: f'{SCR}/G1.bin', 3: f'{SCR}/grid8/G3.bin', 4: f'{SCR}/G2.bin', 5: f'{SCR}/grid8/G5.bin', 6: f'{SCR}/grid8/G6.bin', 7: f'{SCR}/grid8/G7.bin', 8: f'{SCR}/G3.bin'}
def g16(j): return GK8[j // 2] if j % 2 == 0 else f'{SCR}/grid16/G{j}.bin'
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
def wit8(k):
    J = json.load(open(os.path.join(HERE, f'node41_k{k}.json'))); best = (J['recheck']['lmin_full'], f'{SCR}/node41/k{k}/L.bin', f'node41_k{k}')
    p = os.path.join(HERE, f'node42_j{2 * k}.json')
    if os.path.exists(p):
        J2 = json.load(open(p))
        if J2['recheck']['lmin_full'] > best[0]: best = (J2['recheck']['lmin_full'], f'{SCR}/node42/j{2 * k}/L.bin', f'node42_j{2 * k} (top-up)')
    return best
out = dict(n=n, nodes8={}, nodes16={}, D8={}, D16={})
te = []
def mkA(G, Lp, name, mj):
    A = ld(G); A += ld(Lp); sym = float(np.abs(A - A.T).max()); A = 0.5 * (A + A.T); t = time.time(); e = np.linalg.eigvalsh(A); te.append(time.time() - t)
    sv(f'{OUT}/{name}.bin', A); del A
    return dict(G=G, L=Lp, lmin_full=float(e[0]), low3=[float(x) for x in e[:3]], top=float(e[-1]), json_lmin=mj, asym=sym)
for k in range(9):
    mj, Lp, src = wit8(k); r = mkA(GK8[k], Lp, f'A8_{k}', mj); r['src'] = src; out['nodes8'][k] = r; print('A8', k, r['lmin_full'], mj, flush=True)
for j in (1, 3, 5, 7, 9):
    J = json.load(open(os.path.join(HERE, f'node42_j{j}.json'))); r = mkA(g16(j), f'{SCR}/node42/j{j}/L.bin', f'A16_{j}', J['recheck']['lmin_full']); r['src'] = f'node42_j{j}'
    out['nodes16'][j] = r; print('A16', j, r['lmin_full'], flush=True)
res('A')
for h, tag, rng, pth in ((np.pi / 8, 'D8', range(1, 8), lambda k: GK8[k]), (np.pi / 16, 'D16', range(1, 10), g16)):
    for k in rng:
        D = ld(pth(k + 1)); D += ld(pth(k - 1)); D -= 2 * ld(pth(k)); D /= h * h; D = 0.5 * (D + D.T); out[tag][k] = op(D); sv(f'{OUT}/{tag}_{k}.bin', D); del D
        print(tag, k, out[tag][k], flush=True)
out['eigvalsh_s_mean'] = float(np.mean(te))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'prep43.json'), 'w'), indent=1); print('DONE', flush=True); res('end')
