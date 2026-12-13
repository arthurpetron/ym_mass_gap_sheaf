"""A99 Goal 1 (rest-140): Frobenius norms of d0^2 Z over the 140 blocks outside b00 + (+-1,+-1) from the A97/A98 scratch Y_<b>.npy (same 7-pt stencil), by |b|_inf shell, times C_F,rest = 0.27959 (A98: certified sup_psi ||L_psi||_{F->op-form} for the 144 non-b00 blocks jointly, rigorous* float64).
Bound: c_op(L_psi Y_rest) <= C_F,rest * ||Y_rest||_F (psi-uniform).  U(1)-false."""
import sys, os, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
CF = 0.27959; out = {}
for tag, d in (('dm', '/tmp/ym35/a97'), ('Vpi0', '/tmp/ym35/a98/Vpi0'), ('I1', '/tmp/ym35/a98/I1'), ('mid', '/tmp/ym35/a98/mid')):
    if not os.path.exists(f'{d}/Y_{b00}.npy'): out[tag] = 'no Y files'; continue
    sh2 = {}; cnt = {}
    for b in range(nb):
        if b == b00 or b in corner or not os.path.exists(f'{d}/Y_{b}.npy'): continue
        f = float(np.linalg.norm(np.load(f'{d}/Y_{b}.npy'))); s = max(abs(int(keys[b][0])), abs(int(keys[b][1]))); sh2[s] = sh2.get(s, 0.0) + f * f; cnt[s] = cnt.get(s, 0) + 1
    tot = math.sqrt(sum(sh2.values())); ge3 = math.sqrt(sum(v for s, v in sh2.items() if s >= 3)); ge4 = math.sqrt(sum(v for s, v in sh2.items() if s >= 4))
    out[tag] = dict(nblocks_by_shell={str(s): cnt[s] for s in sorted(cnt)}, F_by_shell={str(s): math.sqrt(sh2[s]) for s in sorted(sh2)}, F_rest140=tot, F_ge3=ge3, F_ge4=ge4, cop_bound_rest140=CF * tot, cop_bound_ge3=CF * ge3, cop_bound_ge4=CF * ge4, n_files=sum(cnt.values()))
    log(tag, json.dumps(out[tag]))
json.dump(out, open(os.path.join(HERE, 'a99_rest.json'), 'w'), indent=1)
