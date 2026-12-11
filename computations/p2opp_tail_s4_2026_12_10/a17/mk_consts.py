"""Build a block_comb_mixed consts.json (Se=3 with general cubic p at the end steps, Si=4 spin cut interior, A8 rigorous S=4 constants)
from a dict of S=3 end constants. usage: mk_consts.py in.json key out.json   (in.json: list from opt_p.py or dict with 'consts')"""
import json, sys, math
from decimal import Decimal, ROUND_UP
def up(x, nd=4):
    d = Decimal(repr(float(x)))
    q = Decimal(1).scaleb(d.adjusted() - nd + 1)
    return str(d.quantize(q, rounding=ROUND_UP))
if __name__ == '__main__':
    src = json.load(open(sys.argv[1])); key = sys.argv[2]
    if isinstance(src, list): src = [r for r in src if r['target'] == key][0]
    c = src['consts'] if 'consts' in src else src
    g2_4 = 0.0029
    v3 = max(c['cls+3.00'], c['cls-3.00']); e2 = max(c['cls+2.25'], c['cls-2.25'])
    out = {"Se": "3", "Si": "4", "v": {"3": up(v3), "4": "0.00345"}, "eps": {"3": up(c['eps']), "4": "0.6391"},
           "epsL1": {"3": up(c['L1']), "4": "0.0198"}, "edge": "0.00032", "end2": up(e2),
           "v2": {"4,4": "0.0004", "3,4": up(math.sqrt(c['g2']*g2_4)), "3,3": up(c['g2'])}}
    json.dump(out, open(sys.argv[3], 'w'), indent=1); print(json.dumps(out))
