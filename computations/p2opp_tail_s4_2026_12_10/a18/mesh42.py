"""A42 sec. 3: finer h = pi/16 ||G''|| profile and 10-interval chord-surplus check on [0, 5pi/8] x {0} (S = 2, c0 = 0.715, psi = pi/2, Thm J).
Grid t_j = j pi/16, j = 0..10: even j = 2k -> A40/A41 node G'(k pi/8, 0); odd j -> /tmp/ym35/grid16/G<j>.bin (chain42a.sh).
D2_j = ||G'_{j+1} - 2 G'_j + G'_{j-1}||_op / h^2, j = 1..9 (NUMERIC central second differences = hat-kernel averages of G'' over [t_{j-1}, t_{j+1}];
NOT a certified sup).  Midpoint defect delta_j = ||G'_j - (G'_{j-1} + G'_{j+1})/2||_op = h^2 D2_j / 2 (exact identity), used to test the warm starts:
prediction lmin(G'_j + (L_{j-1} + L_{j+1})/2) >= (m_{j-1} + m_{j+1})/2 - delta_j (concavity of lmin + Weyl, proved).
Intervals I_j = [t_j, t_{j+1}], j = 0..9:  M_j = max(D2_j, D2_{j+1}) with D2_0 -> D2_1 and D2_10 -> D2_9 (local stand-in; PRIMARY),
also M_j^cons = max(M_j, A41 h = pi/8 node values D2^(8)_k at the even nodes touching I_j) and the global max; E_j = h^2 M_j / 8
(remainder of the proved Decoupled PL Chord Theorem, A41), surplus_j = min(m_j, m_{j+1}) - E_j.  m_j: node42_j*.json (odd); even: max(node41_k*.json, node42_j*.json top-up if present), rigorous* float.
Chord surplus is CONDITIONAL on sup_{I_j} ||G''|| <= M_j.  usage: mesh42.py -> mesh42.json.  Nothing binary written."""
import numpy as np, sys, os, json, resource, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, res
SCR = '/tmp/ym35'; h = np.pi / 16; t00 = time.time()
GK = {0: f'{SCR}/G0.bin', 1: f'{SCR}/grid8/G1.bin', 2: f'{SCR}/G1.bin', 3: f'{SCR}/grid8/G3.bin', 4: f'{SCR}/G2.bin', 5: f'{SCR}/grid8/G5.bin'}
def path(j): return GK[j // 2] if j % 2 == 0 else f'{SCR}/grid16/G{j}.bin'
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
m = []; nodes = []; m41 = []
for j in range(11):
    if j % 2 == 0:
        J = json.load(open(os.path.join(HERE, f'node41_k{j // 2}.json'))); src = f'node41_k{j // 2}'; m41.append(J['recheck']['lmin_full'])
        p42 = os.path.join(HERE, f'node42_j{j}.json')
        if os.path.exists(p42):
            J2 = json.load(open(p42))
            if J2['recheck']['lmin_full'] > J['recheck']['lmin_full']: J, src = J2, f'node42_j{j} (top-up of node41_k{j // 2})'
    else:
        J = json.load(open(os.path.join(HERE, f'node42_j{j}.json'))); src = f'node42_j{j}'
    rc = J['recheck']; m.append(rc['lmin_full'])
    if j % 2: m41.append(rc['lmin_full'])
    nodes.append(dict(j=j, t0=j * h, src=src, lmin_full=rc['lmin_full'], init=J['init_lmin'], PV=rc['L_PV_fro'], sym=rc['L_sym'], Lop=rc['L_op'], Gsym=rc['G_sym'], n_eigs=rc['n_eigs'], accepted=J['accepted'], wall=J['total_wall_s'], rss=J['maxrss_MiB']))
D2 = [None] * 11; Gm, G0_, Gp = None, ld(path(0)), ld(path(1))
for j in range(1, 10):
    Gm, G0_, Gp = G0_, Gp, ld(path(j + 1))
    A = Gp + Gm; A -= 2 * G0_; D2[j] = op(A) / h ** 2; del A
    print('D2', j, D2[j], flush=True)
del Gm, G0_, Gp
d8 = json.load(open(os.path.join(HERE, 'eval40_a39p3.json')))['node_second_diff_op']   # A40: k = 1..7 at h = pi/8
D8 = {2 * (i + 1): d8[i] for i in range(len(d8))}
warm = []
for j in (1, 3, 5, 7, 9):
    dl = h * h * D2[j] / 2; pred = 0.5 * (m41[j - 1] + m41[j + 1]) - dl
    warm.append(dict(j=j, init=nodes[j]['init'], avg_m=0.5 * (m41[j - 1] + m41[j + 1]), delta=dl, predicted_lower=pred, holds=nodes[j]['init'] >= pred - 1e-12, final=m[j]))
def prof(Ms, tag, m=m):
    rows = []
    for j in range(10):
        E = h * h * Ms[j] / 8; mm = min(m[j], m[j + 1]); rows.append(dict(j=j, I=[j * h, (j + 1) * h], M=Ms[j], E=E, mmin=mm, surplus=mm - E, ok=mm - E >= 0))
    return dict(profile=tag, intervals=rows, all_ok=all(r['ok'] for r in rows), min_surplus=min(r['surplus'] for r in rows))
DD = [D2[1]] + D2[1:10] + [D2[9]]
loc = [max(DD[j], DD[j + 1]) for j in range(10)]
cons = [max([loc[j]] + [D8[e] for e in (j, j + 1) if e in D8]) for j in range(10)]
glo = [max(D2[1:10])] * 10
out = dict(h=h, m=m, m_A41_even_only=m41, local_A41_even_only=prof(loc, 'PRIMARY M_j, even nodes with the A41 margins only (before the even top-up)', m41), nodes=nodes, D2_pi16=D2, D2_pi8_even_nodes=D8, warm_start_test=warm,
           local=prof(loc, 'PRIMARY: M_j = max(D2_j, D2_{j+1}), D2_0 -> D2_1, D2_10 -> D2_9 (h = pi/16 numeric stand-in)'),
           conservative=prof(cons, 'M_j = max(local, A40 h = pi/8 node D2 at even endpoints)'), global_max=prof(glo, 'M = max_j D2_j (h = pi/16)'),
           caveat="node margins rigorous* (float); chord surplus conditional on sup_{I_j} ||G''|| <= M_j (numeric finite-difference stand-in)")
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'mesh42.json'), 'w'), indent=1)
print('DONE', json.dumps(dict(loc41=(out['local_A41_even_only']['all_ok'], out['local_A41_even_only']['min_surplus']), m=m, D2=D2, warm=[(w['j'], w['init'], w['predicted_lower'], w['holds']) for w in warm], loc=(out['local']['all_ok'], out['local']['min_surplus']), cons=(out['conservative']['all_ok'], out['conservative']['min_surplus']), glo=(out['global_max']['all_ok'], out['global_max']['min_surplus'])))); res('end')
