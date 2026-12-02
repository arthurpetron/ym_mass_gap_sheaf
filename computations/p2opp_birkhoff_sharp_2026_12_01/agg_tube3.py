import json, glob
R = [json.load(open(f)) for f in sorted(glob.glob('results/tube3/c_*.json'))]
need = {f'c_{i}_{j}' for i in range(17) for j in range(i, 17)}; got = {r['tag'] for r in R}
w = min(R, key=lambda r: r['r_certified'])
out = dict(n=len(R), missing=sorted(need - got), r_min=w['r_certified'], r_min_at=(w['a'], w['b']), r_max=max(r['r_certified'] for r in R),
           g0_lo_min=min(r['g0_lo_min'] for r in R), lamLO_min=min(r['lamLO'] for r in R), failed=[(r['a'], r['b']) for r in R if r['r_certified'] <= 0])
out['missing'] = len(out['missing']); print(json.dumps(out)); json.dump(out, open('results/tube3_summary.json', 'w'), indent=1)
