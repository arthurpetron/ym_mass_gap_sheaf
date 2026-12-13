"""A99 Goal 2 (a99_pair.py): corrected orientation of the A88 central pairing at the real point x=(0.73,0.41): T_b = P T_{-b}^T P^T with (-b, pl, sg) = BM[gc][b] (image(gc,r,b) = P A_q[-b] P^T), and Z-level."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
x = (0.73, 0.41); gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]; out = {}
def Tdir(b, y):
    m = sizes[b]; T = np.zeros((m, m), complex)
    for q, r, gi in harm_list(b): T += np.exp(1j * (q[0] * y[0] + q[1] * y[1])) * image(gi, r, b)
    return T
BM0, QH0 = stage(b00, '/tmp/ym35/a99'); l0 = Zb00(Tof(BM0, QH0, x))[2]; BM0.close()
for k in ((1, 1), (1, -1)):
    b = kid[k]; src, pl, sg = BM[gc][b]; Tb = Tdir(b, x); Tm = Tdir(src, x); A = Tm.T; B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]
    Zb = -T7(Tb) / l0 ** 7; Zm = -T7(Tm) / l0 ** 7; A2 = Zm.T; B2 = np.empty_like(A2); B2[np.ix_(pl, pl)] = sg[:, None] * A2 * sg[None, :]
    out[str(k)] = dict(minus_b=list(map(int, keys[src])), rel_T=float(np.abs(Tb - B).max() / np.abs(Tb).max()), rel_Z=float(np.abs(Zb - B2).max() / np.abs(Zb).max()))
    log(k, json.dumps(out[str(k)]))
json.dump(out, open(os.path.join(HERE, 'a99_pair.json'), 'w'), indent=1)
