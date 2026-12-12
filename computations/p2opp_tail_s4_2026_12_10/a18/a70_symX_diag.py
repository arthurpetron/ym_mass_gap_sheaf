"""A70 diagnostic: search the signed rest-link X permutation (linear / antilinear) in the rotor (complex) space against C_k(p1) self-symmetry and C_k(m)->C_k(m'). numeric."""
import numpy as np, sys, os, json, itertools
os.environ.setdefault('DATA25', '/tmp/ym35/a55/kp1'); os.environ.setdefault('BTAG', 'a55p1')
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common25 as C25
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
n = C25.n; d = 14; idx = [tuple(int(x) for x in t) for t in BL.idx]; pos = {t: i for i, t in enumerate(idx)}; p = np.array([pos[(s, b, a)] for s, a, b in idx])
I3 = np.array(np.unravel_index(np.arange(n), (d,) * 3)); P3 = np.ravel_multi_index(p[I3], (d,) * 3)
ld = lambda f: np.fromfile(f, dtype=np.float64).reshape(n, n)
def rot(dirr, k): return C25.rotor_parts(ld(f'{dirr}/C{k}.bin'))
out = {}
for nm, sd, td in (('p1', '/tmp/ym35/a55/kp1', '/tmp/ym35/a55/kp1'), ('m->mp', '/tmp/ym35/a67/k_m0.04', '/tmp/ym35/a70/k_mp')):
    for k in (0, 1, 5):
        Sr, Si = rot(sd, k); Tr, Ti = rot(td, k); sc = max(np.abs(Tr).max(), np.abs(Ti).max())
        for sg in itertools.product((0, 1), repeat=3):
            e = np.array([(-1.0) ** (sg[0] * s + sg[1] * a + sg[2] * b) for (s, a, b) in idx]); E = np.prod(e[I3], axis=0)
            Yr = np.empty_like(Sr); Yr[np.ix_(P3, P3)] = E[:, None] * Sr * E[None, :]
            Yi = np.empty_like(Si); Yi[np.ix_(P3, P3)] = E[:, None] * Si * E[None, :]
            lin = max(np.abs(Yr - Tr).max(), np.abs(Yi - Ti).max()) / sc; anti = max(np.abs(Yr - Tr).max(), np.abs(Yi + Ti).max()) / sc
            out[f'{nm} k{k} sg{sg}'] = (float(lin), float(anti))
        print(nm, k, sorted(((min(v), kk) for kk, v in out.items() if kk.startswith(f'{nm} k{k} ')))[:3], flush=True)
json.dump(out, open('/tmp/ym35/a70/diag.json', 'w'))
