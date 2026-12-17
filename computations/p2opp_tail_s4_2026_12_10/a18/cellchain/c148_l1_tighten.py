# PORTED by cellchain/port.py from ../a148_l1_tighten.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A148 (a148_l1_tighten.py): tighten the L1 arb surplus of A146 by certifying the L1 MID5 Eg rows (0,3), (3,0), (2,1), (1,2), (0,4) with CHOL
(op-norm quality) instead of FRO.  U(1)-false.  Reuses the A146 certification code verbatim (import c146_arb_inputs; that file is NOT modified):
  rowj   : A.stage_rowj with row_plan restricted to MID5 -> 'chol' for the requested layer; journal /tmp/ym35/a148/journal.jsonl (the A146 journal is only read).
  combine: A.stage_combine's code run on the merged journal (A146 + A148 lines), output redirected to /tmp/ym35/a148/combine.json
           (a18/a146_arb_inputs.json is never written).  Certificates as in A146 (CHOL: lam_min >= s - ||E||_F, E enclosed in arb).
Usage: a148_l1_tighten.py run [JA JB] | rowj JA JB J | combine"""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import sys, os, json, time, math, inspect, subprocess
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE)
import c146_arb_inputs as A
OD8 = f'{K.sd("a148")}'; os.makedirs(OD8, exist_ok=True); JR8 = f'{OD8}/journal.jsonl'; JR6 = f'{K.sd("a146")}/journal.jsonl'
A.JR = JR8; A.ER = f'{OD8}/errors.jsonl'
TARGET = {(0, 1)}
def plan148(JA, JB):
    return [(k, 'chol') for k in A.MID5] if (JA, JB) in TARGET else []
A.row_plan = plan148
def stage_combine148():
    src = inspect.getsource(A.stage_combine)
    old = "K.out('a146_arb_inputs.json')"; assert src.count(old) == 1
    src = src.replace(old, "OUT148").replace('def stage_combine(', 'def stage_combine148_(')
    mg = f'{OD8}/merged.jsonl'
    with open(mg, 'w') as f:
        for fn in (JR6, JR8):
            if os.path.exists(fn): f.write(open(fn).read())
    A.JR = mg; A.OUT148 = f'{OD8}/combine.json'; exec(compile(src, 'a146_stage_combine(a148 redirect)', 'exec'), A.__dict__)
    A.stage_combine148_(final=True); A.JR = JR8
    d = json.load(open(A.OUT148)); summ = {md: {nm: dict(surplus=v['min_surplus_lb'], worst=v['worst'], e_ub=v['e_ub'], sources=v['row_sources'], closes=v['closes'])
                                               for nm, v in d['modes'][md]['layers'].items()} for md in ('arb', 'mixed')}
    J8 = [json.loads(l) for l in open(JR8)] if os.path.exists(JR8) else []
    summ['a148_rows'] = dict(n=len(J8), n_pass=sum(1 for x in J8 if x.get('pass_')), max_arb_over_cR=max((x['arb_ub'] / x['cR_float'] for x in J8), default=None),
                             max_arb_over_op=max((x['arb_ub'] / x['float_opnorm'] for x in J8), default=None))
    summ['tag'] = 'U(1)-false; rows rigorous (arb) given regenerated binary64 blocks; layer surplus rigorous* (float64) overall (A146 sec. 4 inherited inputs)'
    json.dump(summ, open(f'{OD8}/summary.json', 'w'), indent=1); A.log('A148 COMBINE', json.dumps({md: {nm: v['surplus'] for nm, v in summ[md].items()} for md in ('arb', 'mixed')}))
def stage_run(JA=0, JB=1):
    rows = A.layer_rows(JA, JB); grid = sorted(set(r['j'] for r in rows)); A.log('a148 driver', JA, JB, 'grid', len(grid))
    for j in grid:
        p = subprocess.run([sys.executable, '-P', os.path.abspath(__file__), 'rowj', str(JA), str(JB), repr(j)])
        if p.returncode != 0: open(A.ER, 'a').write(json.dumps(dict(j=j, rc=p.returncode)) + '\n'); A.log('child failed', j, p.returncode)
    subprocess.run([sys.executable, '-P', os.path.abspath(__file__), 'combine'], check=False); A.log('a148 driver done')
if __name__ == '__main__':
    import flint; flint.ctx.prec = 53
    a = sys.argv[1]
    if a == 'run': stage_run(*(int(x) for x in sys.argv[2:4]))
    elif a == 'rowj': A.stage_rowj(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]))
    elif a == 'combine': stage_combine148()
