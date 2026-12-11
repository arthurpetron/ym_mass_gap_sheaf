"""A41 sec. 3: adaptive chord-mesh count for the t1 = 0 edge [0, pi] x {0} from the DECOUPLED node margins m_k (node41_k*.json, rigorous* float)
and the edge ||G''|| profile (eval40_a39p3.json node second differences k = 1..7, NUMERIC hat-kernel averages, plus endpoint estimates k = 0, 8 by
even reflection G'(-t) = G'(t), G'(pi + t) = G'(pi - t): D2_0 = 2||G'_1 - G'_0||/h^2, D2_8 = 2||G'_7 - G'_8||/h^2 (NUMERIC; evenness assumed, cos-family convention)).
Interval I_k = [k h, (k+1) h], h = pi/8:  M_k = max(D2_k, D2_{k+1}),  E_k = h^2 M_k / 8 (chord remainder of the proved Decoupled PL Chord Theorem),
n_k = max(1, ceil(sqrt(E_k / min(m_k, m_{k+1})))), n_k^(m/2) = max(1, ceil(sqrt(2 E_k / min(m_k, m_{k+1})))).
Sub-node margins are ASSUMED >= min(m_k, m_{k+1}) (each sub-node needs its own independent witness, certified like node41.py).
usage: mesh41.py -> mesh41.json.  Nothing binary written."""
import numpy as np, sys, os, json, math, resource, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, res
SCR = '/tmp/ym35'; h = np.pi / 8; t00 = time.time()
GP = {0: f'{SCR}/G0.bin', 2: f'{SCR}/G1.bin', 4: f'{SCR}/G2.bin', 8: f'{SCR}/G3.bin'}; GP.update({j: f'{SCR}/grid8/G{j}.bin' for j in (1, 3, 5, 6, 7)})
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
ev40 = json.load(open(os.path.join(HERE, 'eval40_a39p3.json'))); d2in = ev40['node_second_diff_op']
A = ld(GP[1]); A -= ld(GP[0]); D20 = 2 * op(A) / h ** 2; del A
A = ld(GP[7]); A -= ld(GP[8]); D28 = 2 * op(A) / h ** 2; del A
D2 = [D20] + list(d2in) + [D28]
m = []; nodes = []
for k in range(9):
    j = json.load(open(os.path.join(HERE, f'node41_k{k}.json'))); rc = j['recheck']
    m.append(rc['lmin_full']); nodes.append(dict(k=k, lmin_full=rc['lmin_full'], init=j['init_lmin'], PV=rc['L_PV_fro'], sym=rc['L_sym'], Lop=rc['L_op'], accepted=j['accepted'], wall=j['total_wall_s'], rss=j['maxrss_MiB']))
def count(prof, tag):
    rows = []; ok = True
    for k in range(8):
        Mk = prof[k]; E = h * h * Mk / 8; mm = min(m[k], m[k + 1])
        if mm <= 0: rows.append(dict(k=k, M=Mk, E=E, mmin=mm, n=None, n_half=None)); ok = False; continue
        rows.append(dict(k=k, M=Mk, E=E, mmin=mm, direct_ok=E <= mm, n=max(1, math.ceil(math.sqrt(E / mm))), n_half=max(1, math.ceil(math.sqrt(2 * E / mm)))))
    tot = sum(r['n'] for r in rows) if ok else None; toth = sum(r['n_half'] for r in rows) if ok else None
    return dict(profile=tag, intervals=rows, cells=tot, cells_half=toth, nodes=None if tot is None else tot + 1, nodes_half=None if toth is None else toth + 1)
loc = [max(D2[k], D2[k + 1]) for k in range(8)]; glob_ = [max(D2)] * 8
DI = list(d2in); inter = [DI[0]] + [max(DI[k - 1], DI[k]) for k in range(1, 7)] + [DI[6]]; ginter = [max(DI)] * 8
evcheck = dict(first_diff_0=ev40['node_first_diff_op'][0], first_diff_7=ev40['node_first_diff_op'][7],
               even_prediction_0=0.5 * h * DI[0], note="if G'(t0,0) were even about t0 = 0 (resp. pi), ||G_1 - G_0||/h would be ~ (h/2)||G''|| ~ 1.1e-4; measured 5.40e-4 => evenness NOT supported; reflection D2_0, D2_8 = 2||dG||/h^2 are dominated by the first-derivative term and are discarded as stand-ins")
out = dict(h=h, D2_profile=D2, D2_note='k=1..7: eval40 node 2nd diffs (numeric hat averages); k=0,8: even-reflection estimates (numeric)', m=m, nodes=nodes,
           interior=count(inter, 'interior only: I_0 -> D2_1, I_k -> max(D2_k, D2_{k+1}) k=1..6, I_7 -> D2_7 (PRIMARY)'), interior_global=count(ginter, 'M = max_{k=1..7} D2_k = 2.629e-3'),
           local=count(loc, 'with reflection endpoints (NOT supported, see evenness_check)'), global_max=count(glob_, 'M = max over all incl. reflection endpoints'), evenness_check=evcheck,
           caveat='N_adapt uses pointwise finite-difference ||G\'\'|| stand-ins (not a certified sup over each interval); sub-node margins assumed >= min(m_k, m_{k+1}).')
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'mesh41.json'), 'w'), indent=1); print('DONE', json.dumps(dict(D2=D2, m=m, interior=(out['interior']['cells'], out['interior']['cells_half']), ig=(out['interior_global']['cells'], out['interior_global']['cells_half']), local=(out['local']['cells'], out['local']['cells_half']), glob=(out['global_max']['cells'], out['global_max']['cells_half'])))); res('end')
