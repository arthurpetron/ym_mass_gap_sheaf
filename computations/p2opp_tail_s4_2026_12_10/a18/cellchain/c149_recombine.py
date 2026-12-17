# PORTED by cellchain/port.py from ../a149_recombine.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A149 scratch (NOT committed): recombine A148 layer surpluses with ERR_psi / TAIL20 evaluated at M = 719.9954343747008 (A147).
Variant B additionally replaces the aliasing ERR = 7.2e-5 by the A147 value 4.674868294450989e-05.  U(1)-false."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import cellcfg as K
import sys, os, json, inspect
sys.path.insert(0, os.getcwd())
import c146_arb_inputs as A
import c148_l1_tighten  # sets A.JR to /tmp/ym35/a148/journal.jsonl and A.row_plan
OUT = f'{K.sd("a149")}'; os.makedirs(OUT, exist_ok=True)
mg = f'{OUT}/merged.jsonl'
with open(mg, 'w') as f:
    for fn in (f'{K.sd("a146")}/journal.jsonl', f'{K.sd("a148")}/journal.jsonl'): f.write(open(fn).read())
A.JR = mg
MNEW = json.load(open(K.inp('a147_M.json')))['M_pi24_ub']
src0 = inspect.getsource(A.stage_combine).replace('sc = exact_scalars()', 'sc = es_new()')
ES = inspect.getsource(A.exact_scalars)
def run(tag, Mval, err_alias):
    src = src0; o1 = "Mq = Fr(10678, 10)"; o2 = "K.out('a146_arb_inputs.json')"
    assert ES.count(o1) == 1 and src.count(o2) == 1, (ES.count(o1), src.count(o2))
    from fractions import Fraction
    A.es_new = None; exec(compile(ES.replace(o1, f"Mq = Fr({repr(Mval)})").replace('def exact_scalars(', 'def es_new('), 'es', 'exec'), A.__dict__)
    src = src.replace(o2, "OUTF")
    if err_alias is not None:
        o3 = "ERR = arb(P.ERR)"; assert src.count(o3) == 1; src = src.replace(o3, f"ERR = arb({repr(err_alias)})")
    src = src.replace('def stage_combine(', f'def sc_{tag}(')
    A.OUTF = f'{OUT}/combine_{tag}.json'; exec(compile(src, 'a146 combine ' + tag, 'exec'), A.__dict__)
    getattr(A, f'sc_{tag}')(final=True); d = json.load(open(A.OUTF))
    return dict(M=d['scalars']['M_input'], ERR_psi=d['scalars']['ERR_psi_exact_ub'], TAIL20=d['scalars']['TAIL20_exact_ub'], ERR_alias=err_alias if err_alias is not None else K.ERR,
                arb={L: v['min_surplus_lb'] for L, v in d['modes']['arb']['layers'].items()}, mixed={L: v['min_surplus_lb'] for L, v in d['modes']['mixed']['layers'].items()})
res = dict(base_M1067_8=run('base', 1067.8, None), A_ERR_psi_TAIL20_Mnew=run('A', MNEW, None))
E147 = json.load(open(K.inp('a147_M.json')))['err_per_direction_ub']
res['B_also_alias_ERR_A147'] = run('B', MNEW, E147)
json.dump(res, open(f'{OUT}/result.json', 'w'), indent=1); print(json.dumps(res, indent=1))
