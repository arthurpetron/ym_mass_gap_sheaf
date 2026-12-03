"""Re-verify a saved SCS dual (fam_cert run) with the corrected dual unpacking.  usage: reverify.py a b cT s1 s2 tag"""
import numpy as np, sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famsdp import *
a, b, cT, s1, s2, tag = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2
free = [x for x in range(4) if x not in (s1, s2)]; order = sorted(free + [s2]); slots = ['circ' if x == s2 else 'free' for x in order]
GN, GD = family_G(W, sig, tail, {s1: slice_q(0.0)}, [s2], free); del W, K; n = GN.shape[0]; Gc = cT * GD - GN; del GN, GD
F = Fam(slots); y = np.load(f'results/famcert_{tag}_dual.npz')['y']
v = verify(F, Gc, dict(y=y), n); v.pop('lmin_blocks')
out = dict(th=th, cT=cT, slice_links=(s1, s2), free=free, n=n, tail=tail, **v, certified=bool(v['g_lower'] > 0),
           statement=f'h(x) <= {cT} for all x with links {s1},{s2} on the off-diagonal slice (any phases), links {free} arbitrary, static twist {th}, s<=2 float model')
print(json.dumps(out, indent=1)); json.dump(out, open(f'results/famcert_{tag}.json', 'w'), indent=1)
