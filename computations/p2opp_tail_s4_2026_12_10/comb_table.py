
import sys; sys.path.insert(0, '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10')
import math, json
from comb_bound import E_bound
D2 = 3.5893583586627793
rows = []
for g in [3.3252e-3, 3.5e-3, 4e-3, 5e-3, 6e-3, 7e-3, 8e-3, 8.5e-3]:
    E, F, nm = E_bound(g, max(1.171e-5, (g/3.3252e-3)**2*1.171e-5), 0.6391067)
    dD = 2*math.log((1+E)/(1-E)) if E < 1 else float('inf')
    rows.append(dict(gamma4=g, E=E, dDelta=dD, Delta_S4_allowed=6.30-dD))
    print(f'gamma4={g:.5f}: E={E:.4f}  dDelta={dD:.4f}  => Delta(B) <= Delta(B_4^ex) + {dD:.4f}; closes 6.30 iff Delta(B_4^ex) <= {6.30-dD:.4f}')
json.dump(rows, open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/comb_bound_S4.json','w'), indent=1)
