"""A44 prep (strictly serial, NUMERIC setup; extends prep43.py to [5pi/8, pi]): node matrices A = G'(t0, 0) + L for the new odd midpoints j = 11, 13, 15
(node44 witnesses) and, if an A44 top-up node44_j<2k>.json beats the A41/A42 witness, a refreshed even node A8_k; finite-difference second-derivative matrices
D2 = (G'_{j+1} - 2 G'_j + G'_{j-1}) / h^2 at h = pi/16 for j = 10..15 (completing the j = 1..15 profile with prep43.py's j = 1..9).
Raw float64 scratch in /tmp/ym35/a44 (NOT committed).  Records full-eigvalsh lmin(A) (rigorous* float re-check) and ||D2||_op (numeric).  -> prep44.json"""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, res
SCR = '/tmp/ym35'; OUT = f'{SCR}/a44'; os.makedirs(OUT, exist_ok=True); t00 = time.time()
GK8 = {0: f'{SCR}/G0.bin', 1: f'{SCR}/grid8/G1.bin', 2: f'{SCR}/G1.bin', 3: f'{SCR}/grid8/G3.bin', 4: f'{SCR}/G2.bin', 5: f'{SCR}/grid8/G5.bin', 6: f'{SCR}/grid8/G6.bin', 7: f'{SCR}/grid8/G7.bin', 8: f'{SCR}/G3.bin'}
def g16(j): return GK8[j // 2] if j % 2 == 0 else f'{SCR}/grid16/G{j}.bin'
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
P43 = json.load(open(os.path.join(HERE, 'prep43.json')))
out = dict(n=n, nodes8={}, nodes16={}, D16={})
def mkA(G, Lp, name, mj):
    A = ld(G); A += ld(Lp); sym = float(np.abs(A - A.T).max()); A = 0.5 * (A + A.T); e = np.linalg.eigvalsh(A)
    sv(f'{OUT}/{name}.bin', A); del A
    return dict(G=G, L=Lp, A=f'{OUT}/{name}.bin', lmin_full=float(e[0]), low3=[float(x) for x in e[:3]], top=float(e[-1]), json_lmin=mj, asym=sym)
for k in (5, 6, 7, 8):
    p = os.path.join(HERE, f'node44_j{2 * k}.json'); old = P43['nodes8'][str(k)]
    if os.path.exists(p):
        J = json.load(open(p))
        if J['recheck']['lmin_full'] > old['lmin_full']:
            r = mkA(GK8[k], f'{SCR}/node44/j{2 * k}/L.bin', f'A8_{k}', J['recheck']['lmin_full']); r['src'] = f'node44_j{2 * k} (A44 top-up)'; out['nodes8'][k] = r
            print('A8 top-up', k, r['lmin_full'], 'was', old['lmin_full'], flush=True); continue
    out['nodes8'][k] = dict(A=f'{SCR}/a43/A8_{k}.bin', lmin_full=old['lmin_full'], src=old.get('src', 'prep43'))
for j in (11, 13, 15):
    J = json.load(open(os.path.join(HERE, f'node44_j{j}.json'))); r = mkA(g16(j), f'{SCR}/node44/j{j}/L.bin', f'A16_{j}', J['recheck']['lmin_full']); r['src'] = f'node44_j{j}'
    out['nodes16'][j] = r; print('A16', j, r['lmin_full'], flush=True)
res('A')
h = np.pi / 16
for k in range(10, 16):
    D = ld(g16(k + 1)); D += ld(g16(k - 1)); D -= 2 * ld(g16(k)); D /= h * h; D = 0.5 * (D + D.T); out['D16'][k] = op(D); sv(f'{OUT}/D16_{k}.bin', D); del D
    print('D16', k, out['D16'][k], flush=True)
out['D16_full_profile_1_15'] = {**{int(k): v for k, v in P43['D16'].items()}, **out['D16']}
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'prep44.json'), 'w'), indent=1); print('DONE', flush=True); res('end')
