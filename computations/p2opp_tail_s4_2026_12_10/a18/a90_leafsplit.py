"""A90 Goal 1 (a90_leafsplit.py): finish leaf 212 (last of the 15 worst V_pi0 leaves) by continuing the A89 recursive block-only refinement.  U(1)-false.
Machinery identical to a89_leafsplit.py (exec'd verbatim up to its driver): A86 centre()/leafdata(), L2 residual, L3 inner disc, NESTED L4 branch identity vs the
A86 parent centre of leaf 212, A87 plain-Weyl lemma ub/mu < 1 for blocks (1,-1),(1,1) (A88 C-T pairing lemma -> all four (+-1,+-1)).
Resume: the 10 A89-certified boxes of 212 are reused from a89_leafsplit.json (deterministic, same code); the 3 open boxes
  [[0,1],[1,0]] (1.0119), [[0,1],[1,1]] (1.0082) and the unsplit kid [[1,1]] (1.1398) are re-evaluated and recursively bisected (A86 rule) to depth DMAX.
Exact tiling check in rational arithmetic (fractions.Fraction of the float endpoints): certified boxes inside B, pairwise interior-disjoint, volume sum == vol(B).
rigorous* (float); ||W||^2 = 4.1114 (A64) caveat applies downstream."""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('OUT82', '/tmp/ym35/a90'); os.makedirs(os.environ['OUT82'], exist_ok=True)
os.environ.setdefault('DMAX', '5'); os.environ.setdefault('WALLCAP1', '2700')
SRC = open(os.path.join(HERE, 'a89_leafsplit.py')).read(); SRC = SRC[:SRC.index("TG = [int(v)")]
__file__ = os.path.join(HERE, 'a89_leafsplit.py'); exec(compile(SRC, 'a89_leafsplit_head', 'exec'))
from fractions import Fraction as Fr
A89 = json.load(open(os.path.join(HERE, 'a89_leafsplit.json')))['leaves']['212']
gi = 212; tid, l, cP = LV[gi]; box = l['box']; ltP = complex(*cP['lam']); assert tid == A89['tile']
OPEN = [[[0, 1], [1, 0]], [[0, 1], [1, 1]], [[1, 1]]]
reused = [b for b in A89['boxes'] if b['certified']]; acc = []
ok = True
for p in OPEN:
    src = [b for b in A89['boxes'] if b['path'] == p][0]
    ok = rec(src['box'], cP, ltP, p, gi, len(p), acc) and ok
newcert = [a for a in acc if a['certified']]; cert = reused + newcert
def V(bx): 
    v = Fr(1)
    for a, bb in bx: v *= Fr(bb) - Fr(a)
    return v
VB = V(box); inside = all(Fr(box[i][0]) <= Fr(a) and Fr(bb) <= Fr(box[i][1]) for c in cert for i, (a, bb) in enumerate(c['box']))
def overl(b1, b2): return all(max(Fr(x[0]), Fr(y[0])) < min(Fr(x[1]), Fr(y[1])) for x, y in zip(b1, b2))
nov = sum(overl(cert[i]['box'], cert[j]['box']) for i in range(len(cert)) for j in range(i + 1, len(cert)))
vs = sum((V(c['box']) for c in cert), Fr(0)); exact = bool(vs == VB and nov == 0 and inside)
dep = {}
for c in cert: dep[len(c['path'])] = dep.get(len(c['path']), 0) + 1
rows = [x for c in cert for x in c['rows']]
out = dict(leaf=gi, tile=tid, DMAX=DMAX, parent_mu=Cc['leaves'][gi]['mu'], reused_A89_cert_boxes=len(reused), new_evals=STAT['evals'], new_boxes=acc,
    n_cert_boxes=len(cert), cert_by_depth=dep, cert_volume_frac=float(vs / VB), cert_volume_exact_equal=bool(vs == VB), n_interior_overlaps=int(nov), all_inside=bool(inside),
    exact_tiling=exact, certified=bool(ok and exact), max_ub_over_mu=max(c['max_ub_over_mu'] for c in cert), min_cert_margin=float(1 - max(c['max_ub_over_mu'] for c in cert)),
    max_ub_over_mu_blk={str(k): max(x['ub_over_mu'] for x in rows if x['key'] == k) for k in ([1, -1], [1, 1])},
    min_mu=min(c['mu'] for c in cert), max_r_in=max(c['r_in'] for c in cert), all_branch_same=all(c['branch_same'] for c in cert))
import resource
out['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024; out['wall_s'] = time.time() - t00
out['label'] = 'nested-L4 + plain-Weyl + C-T pairing proved; numbers rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)'
json.dump(out, open(os.path.join(HERE, 'a90_leafsplit.json'), 'w'), indent=1, default=J)
try: os.remove(SF)
except Exception: pass
log('LEAF212', json.dumps({k: v for k, v in out.items() if k != 'new_boxes'}, default=J))
