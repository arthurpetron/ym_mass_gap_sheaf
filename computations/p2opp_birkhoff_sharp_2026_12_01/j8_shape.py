"""(3) Shape of the steered (j8) maximisers: is x* = g * slice * h for collective g, h?  Test: the relative holonomies
z_a z_1^{-1} (left frame) and z_1^{-1} z_a (right frame) must all lie in one U(1) (parallel axes); report the axes and the
angle between the common axes and the e3 axis of the twists.  Uses the argmax stored in results/steer_j8.json.  NUMERIC."""
import numpy as np, json
def qm(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return np.array([a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2])
def inv(q): return q * np.array([1, -1, -1, -1])
o = json.load(open('results/steer_j8.json'))[0]
# recompute argmax: steer.py stored only summary; rerun quick local opt is costly -> stored? fall back
print(o.keys())
