"""A106 step 1 (a106_sym.py): census and D4 / central-pairing orbit structure of the |b|_inf = 3 shell of the 145-block model (exact, from the block key table and the A56 block permutation table BM).  U(1)-false, proved (combinatorial / table lookup)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
binf = {b: max(abs(int(keys[b][0])), abs(int(keys[b][1]))) for b in range(nb)}
census = {s: sum(1 for b in binf if binf[b] == s) for s in range(9)}
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]
sh3 = [b for b in range(nb) if binf[b] == 3]
res = dict(census=census, census_sum=sum(census.values()), n_ge4=sum(census[s] for s in range(4, 9)), nb=nb)
orb = []; seen = set()
for b in sh3:
    if b in seen: continue
    O = sorted(set(BM[gi][b][0] for gi in range(8))); seen.update(O); stab = [gi for gi in range(8) if BM[gi][b][0] == b]
    orb.append(dict(rep=list(map(int, keys[b])), size=len(O), members=[list(map(int, keys[c])) for c in O], m=[sizes[c] for c in O], stab_order=len(stab), orbit_stabilizer_ok=(len(O) * len(stab) == 8)))
res['orbits'] = orb
res['shell3'] = [dict(b=int(b), key=list(map(int, keys[b])), m=sizes[b], partner=list(map(int, keys[BM[gc][b][0]])), pair_ok=(BM[gc][BM[gc][b][0]][0] == b)) for b in sh3]
res['reps'] = [list(map(int, keys[b])) for b in sh3 if (int(keys[b][0]) > 0 or (int(keys[b][0]) == 0 and int(keys[b][1]) > 0))]
res['m_sum_shell3'] = sum(sizes[b] for b in sh3); res['m_sum_ge4'] = sum(sizes[b] for b in range(nb) if binf[b] >= 4); res['m_sum_all'] = sum(sizes)
json.dump(res, open(os.path.join(HERE, 'a106_sym.json'), 'w'), indent=1); print(json.dumps(res)[:3000])
