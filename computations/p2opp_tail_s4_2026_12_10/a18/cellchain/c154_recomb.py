# PORTED by cellchain/port.py from ../a154_recomb.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A154 (a154_recomb.py): recombination of the A140 layer surpluses with convention C-acc, sharper form, plus FAC on ERR/TAIL20/ERR_psi (review of Addendum 152, gap 1).  U(1)-false.
Imports a153_acc_cert / a151_lmi_poly (committed code unchanged) and patches their combine sources at run time (as a153 did).
(i) FAC fix: ERR, TAIL20 and ERR_psi are multiplied by FAC150 (as EU, K2t, K4, REST already are in A150).
(ii) sharper injection: G_true = H + Delta, ||Delta|| <= delta_acc, so Delta >= -delta I and the Schur data shift as m -> m - X, Lambda -> Lambda - X' with the same shift X = 2 FAC150 delta_acc
     on both (review: Delta enters as -2 F delta I, shifting m and Lambda equally); den = Lambda - m - e_QQ is unchanged and sv = (m - X) - e_PP - e_PQ^2/den, i.e. surplus_new = surplus - X exactly.
Outputs: a154_recomb.json.  Scratch /tmp/ym35/a154.  Stages: run."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import os, sys, json, time, inspect
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE)
import c153_acc_cert as C3
import c146_arb_inputs as A, c151_lmi_poly as P1
from flint import arb
SC4 = f'{K.sd("a154")}'; os.makedirs(SC4 + '/comb', exist_ok=True)
def main():
    D3 = json.load(open(K.out('a153_acc.json'))); D5 = json.load(open(K.out('a150_rest.json')))
    dacc = arb(D3['delta_acc_ub']); FAC = arb(D5['FAC']); X = 2 * FAC * dacc
    src = inspect.getsource(P1.stage_combine)
    reps = [("open(K.out('a151_lmi_poly.json'), 'w')", "open(OUT153, 'w')"),
            ("os.makedirs(f'{SC}/comb', exist_ok=True)", "os.makedirs(f'{SC153}/comb', exist_ok=True)"),
            ("open(f'{SC}/comb/{f_}', 'w')", "open(f'{SC153}/comb/{f_}', 'w')"),
            ("R5.SC = f'{SC}/comb'; R5.OUT151 = f'{SC}/comb/a150_style.json';", "srcR = srcR.replace(INJ_OLD, INJ_NEW); assert srcR.count('DACC154') == 1 and srcR.count('FAC150 + sc') == 1 and srcR.count(\"'ERR_psi'] * FAC150\") == 1; R5.SC = f'{SC153}/comb'; R5.OUT151 = f'{SC153}/comb/a150_style.json';"),
            ("out = dict(addendum=151,", "out = dict(addendum=154,")]
    for a_, b_ in reps:
        assert src.count(a_) == 1, a_
        src = src.replace(a_, b_)
    src = 'def combine154():' + src[len('def stage_combine():'):]
    P1.SC153 = SC4; P1.OUT153 = f'{SC4}/a151_style.json'; P1.INJ_OLD = "    src = src0\n"
    P1.INJ_NEW = ("    reps.append((\"sv = mm - e['PP'] - e['PQ'] ** 2 / den\", \"sv = mm - DACC154 - e['PP'] - e['PQ'] ** 2 / den\"))\n"
                  "    reps.append((\"s2 * (ERR + sc['TAIL20'][j] + arb(EU[j]))\", \"s2 * (ERR * FAC150 + sc['TAIL20'][j] * FAC150 + arb(EU[j]))\"))\n"
                  "    reps.append((\"+ REST + sc['ERR_psi'])\", \"+ REST + sc['ERR_psi'] * FAC150)\"))\n    src = src0\n")
    exec(compile(src, 'a151 combine (a154 patched)', 'exec'), P1.__dict__)
    res = {}
    for tag, x in (('fac_only', arb(0)), ('sharp', X)):
        A.DACC154 = x; P1.combine154(); d_ = json.load(open(P1.OUT153)); res[tag] = d_['surplus']['rigorous']['layers']
    base = json.load(open(K.out('a151_lmi_poly.json')))['surplus']['rigorous']['layers']
    old152 = D3['surplus_with_C_acc']
    out = dict(addendum=154, tag='U(1)-false; verified binary64 + arb; C-acc conditional on bitwise reproduction (see a154_modefro)', delta_acc_ub=D3['delta_acc_ub'], FAC=D5['FAC'], X_2FACdelta=float(X.mid()) + float(X.rad()),
               surplus_A151=base, surplus_fac_fix_only=res['fac_only'], surplus_sharp=res['sharp'], surplus_A152_form=old152,
               fac_fix_effect_rel={L: (res['fac_only'][L] - base[L]) / base[L] for L in base}, sharp_minus_A152={L: res['sharp'][L] - old152[L] for L in base},
               sharp_equals_facfix_minus_X={L: res['sharp'][L] - (res['fac_only'][L] - (float(X.mid()) + float(X.rad()))) for L in base}, closes={L: res['sharp'][L] > 0 for L in base},
               generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(K.out('a154_recomb.json'), 'w'), indent=1); print('A154', json.dumps({k: out[k] for k in ('X_2FACdelta', 'surplus_fac_fix_only', 'surplus_sharp', 'fac_fix_effect_rel', 'sharp_equals_facfix_minus_X', 'closes')}), flush=True)
if __name__ == '__main__': main()
