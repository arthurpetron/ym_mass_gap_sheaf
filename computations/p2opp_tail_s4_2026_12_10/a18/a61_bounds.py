"""A61 bounds: global trig-polynomial derivative bounds on all of R^2 (hence on Delta) from the 16 rep norms (a61_harm.json), proved given (1a):
sup ||d0^a d1^b T_ex|| <= sum_{85 q} |q0|^a |q1|^b ||A_q||, ||A_{g q}|| = ||A_q|| (signed permutations; A_{-q} = A_q^dagger).  Norm per rep: op (svdvals, max over blocks) and the
certified-type upper bound min(||.||_F, sqrt(||.||_1 ||.||_inf)) (max over blocks; block-diagonal).  rigorous* (float).  -> a61_bounds.json"""
import json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); H = json.load(open(os.path.join(HERE, 'a61_harm.json')))
def orbit(q):
    s = set(); q0, q1 = q
    for a, b in ((q0, q1), (q1, q0)):
        for sa in (1, -1):
            for sb in (1, -1): s.add((sa * a, sb * b))
    return s
out = dict(norm_kind={}, bounds={})
for kind in ('op', 'ub'):
    tot = {}; 
    for (a, b) in ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (4, 0)):
        s = 0.0
        for qs, v in H['rep_norms'].items():
            q = tuple(json.loads(qs.replace('(', '[').replace(')', ']'))); nv = v['op_max'] if kind == 'op' else min(v['fro_max'], v['l1inf_max'])
            for qq in orbit(q): s += abs(qq[0]) ** a * abs(qq[1]) ** b * nv
        tot[f'd0^{a} d1^{b}'] = s
    out['bounds'][kind] = tot
out['rep_op'] = {k: v['op_max'] for k, v in H['rep_norms'].items()}; out['rep_ub'] = {k: min(v['fro_max'], v['l1inf_max']) for k, v in H['rep_norms'].items()}
out['orbit_sizes'] = {k: len(orbit(tuple(json.loads(k.replace('(', '[').replace(')', ']'))))) for k in H['rep_norms']}; out['n_harm'] = sum(out['orbit_sizes'].values())
json.dump(out, open(os.path.join(HERE, 'a61_bounds.json'), 'w'), indent=1); print(json.dumps(out, indent=1))
