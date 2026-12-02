"""Aggregate grid certificates: coverage of the static box and the kappa-lemma budget."""
import json, glob, numpy as np
L = 3.3027039375351177 * (1 + 1e-12)     # lip_f.py (arb)
rows = {}
for f in sorted(glob.glob('results/cert_grid_*.json')):
    for o in json.load(open(f)): rows[(round(o['a'], 3), round(o['b'], 3))] = o
c = [round(-0.24 + 0.03 * i, 3) for i in range(17)]
need = [(c[i], c[j]) for i in range(17) for j in range(i, 17)]
missing = [p for p in need if p not in rows]; bad = [p for p, o in rows.items() if not o['ok']]
okrows = [o for o in rows.values() if o['ok']]
Dc = max(o['Delta_centre_bound'] for o in okrows) if okrows else None
delta = 0.03; kappa_term = 4 * 7 * L * delta
summ = dict(centres_needed=len(need), certified=len(okrows), failed=bad, missing=missing,
            max_h_slice_grid=max(o['h_slice_grid_max'] for o in okrows), argmax=max(okrows, key=lambda o: o['h_slice_grid_max'])[ 'th'],
            min_D_over_s0=min(o['D_min_over_s0'] for o in okrows), max_eta_rel=max(o['eta_rel'] for o in okrows), max_beta=max(o['beta'] for o in okrows),
            min_gap_ratio=min(o['gap_ratio'] for o in okrows), max_gap_ratio=max(o['gap_ratio'] for o in okrows),
            min_refined_lower=min(o['min_lower'] for o in okrows), Delta_centre=Dc, kappa_term=kappa_term,
            Delta_cell_bound=Dc + kappa_term if Dc else None, L=L,
            sequence_budget_L1=(6.30 - Dc) / (4 * L) if Dc else None)
print(json.dumps(summ, indent=1)); json.dump(summ, open('results/grid_summary.json', 'w'), indent=1)
