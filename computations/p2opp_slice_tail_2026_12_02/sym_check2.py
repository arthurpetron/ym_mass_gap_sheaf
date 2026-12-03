"""Ring symmetries of h, extended: perm x per-component sign patterns x global q -> u q v (u, v from a finite set).  NUMERIC."""
import numpy as np, sys, os, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
a, b = (float(sys.argv[1]), float(sys.argv[2])) if len(sys.argv) > 2 else (0.0, 0.0)
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-7); res('kern')
def mul(p, q):
    a1, b1, c1, d1 = [p[..., i] for i in range(4)]; a2, b2, c2, d2 = [q[..., i] for i in range(4)]
    return np.stack([a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2], -1)
s = 1 / np.sqrt(2); U = [np.array(x, float) for x in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(s,s,0,0),(s,0,s,0),(s,0,0,s)]]
signs = [np.array(x, float) for x in itertools.product([1, -1], repeat=4) if x[0] == 1]
rng = np.random.default_rng(3); Q = rng.normal(size=(30, 4, 4)); Q /= np.linalg.norm(Q, axis=2)[:, :, None]
h0 = K.h(Q.reshape(-1, 16))[0]; out = []
for perm in itertools.permutations(range(4)):
    for sg in signs:
        for u in U:
            for v in U:
                Q2 = mul(mul(u, Q[:, list(perm), :] * sg), v)
                e = float(np.max(np.abs(K.h(Q2.reshape(-1, 16))[0] - h0) / np.abs(h0)))
                if e < 1e-8: out.append((perm, sg.tolist(), u.tolist(), v.tolist(), e))
print('found', len(out)); [print(o) for o in out]
json.dump(dict(th=th, syms=out), open(f'results/sym_check2_{a}_{b}.json', 'w'), indent=1); res('end')
