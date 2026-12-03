"""Basic scales: lambda0 (S=2), top of spectrum, f(e), int f, norms. NUMERIC."""
import numpy as np, sys
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from blocks import *
w = 0.779
fe = sum((t + 1) ** 2 * w ** (t * (t + 2)) for t in range(40)); print('f(e)=', fe, 'f(e)^4', fe ** 4)
th = (np.pi / 2, np.pi / 2); A4 = pair_mats(th)
specs = {}
for key, I in BLK.items():
    lam = np.linalg.eigvalsh(Tblock(A4, I)); specs[key] = lam
lam0 = max(l.max() for l in specs.values()); lmin = min(l.min() for l in specs.values())
print('lambda0', lam0, 'most negative', lmin, 'ratio', lmin / lam0)
neg = sorted([(l.min() / lam0, k) for k, l in specs.items()])[:5]; print('most neg blocks', neg)
allr = np.sort(np.concatenate([np.abs(l) for l in specs.values()]))[::-1] / lam0; print('top |lam| ratios', allr[:12])
negs = np.concatenate([l[l < 0] for l in specs.values()]) / lam0; print('num neg', len(negs), 'sum |neg|^7', np.sum(np.abs(negs) ** 7))
res('end')
