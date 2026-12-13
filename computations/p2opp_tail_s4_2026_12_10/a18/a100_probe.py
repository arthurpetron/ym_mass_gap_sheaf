import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
from collections import Counter
binf = {b: max(abs(int(keys[b][0])), abs(int(keys[b][1]))) for b in range(nb)}
print('nb', nb, Counter(binf.values()))
for s in (2,3,4):
    print(s, [(b, tuple(map(int, keys[b])), sizes[b]) for b in range(nb) if binf[b]==s])
print('sizes by shell', {s: sorted(set(sizes[b] for b in range(nb) if binf[b]==s)) for s in range(0,9)})
print('GL', [(p, e, f((1,2))) for p,e,f in GL])
print(type(BM), len(BM), BM[0][0] if not hasattr(BM[0],'keys') else '')
log('ok')
