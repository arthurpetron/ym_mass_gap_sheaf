"""A102 step 2 (a102_hess.py): 5-block model (b00 + (+-1,+-1)) 2D Hessian Y0 = d0^2 Z, Y1 = d1^2 Z, Y01 = d0 d1 Z at a Delta_2D probe by the 9-point central FD stencil h = 0.02 (O(h^2)); env TAG, XA, XB.  Z definitions / pairing as a99_y.py.
Scratch /tmp/ym35/a102/<TAG>/{Y0,Y1,Y01}/Y_<b>.npy.  U(1)-false, numeric (FD h=0.02; validated against A99 h=0.01 7-pt stencil at E0 by Frobenius norms)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
TAG = os.environ['TAG']; PX = eval(os.environ['XA']); PY = eval(os.environ['XB']); OUT = '/tmp/ym35/a102/' + TAG; H = 0.02
W = {'Y0': {(1, 0): 1, (0, 0): -2, (-1, 0): 1}, 'Y1': {(0, 1): 1, (0, 0): -2, (0, -1): 1}, 'Y01': {(1, 1): 1, (1, -1): -1, (-1, 1): -1, (-1, -1): 1}}
SC = {'Y0': 1 / H ** 2, 'Y1': 1 / H ** 2, 'Y01': 1 / (4 * H ** 2)}
for c in W: os.makedirs(f'{OUT}/{c}', exist_ok=True)
GRID = sorted(set(k for c in W for k in W[c])); pt = lambda g: (PX + g[0] * H, PY + g[1] * H)
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]
def Pcong(pl, sg, A):
    B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
def is_rep(b): k = keys[b]; return int(k[0]) > 0 or (int(k[0]) == 0 and int(k[1]) > 0)
BM_, QH = stage(b00, OUT); l0 = {}; m0 = BM_.m; Yb = {c: np.zeros((m0, m0), complex) for c in W}
for g in GRID:
    T = Tof(BM_, QH, pt(g)); Z, w, l = Zb00(T); l0[g] = l
    for c in W:
        if g in W[c]: Yb[c] += W[c][g] * Z
    del Z, T
BM_.close(); norms = {}
for c in W: Yb[c] *= SC[c]; np.save(f'{OUT}/{c}/Y_{b00}.npy', Yb[c])
norms[str(b00)] = {c: float(np.linalg.norm(Yb[c])) for c in W}; log('b00 done', json.dumps(norms[str(b00)])); del Yb
corner = [b for b in range(nb) if abs(int(keys[b][0])) == 1 and abs(int(keys[b][1])) == 1]
for b in [b for b in corner if is_rep(b)]:
    BMb, QHb = stage(b, OUT); m = sizes[b]; Yc = {c: np.zeros((m, m), complex) for c in W}
    for g in GRID:
        T = Tof(BMb, QHb, pt(g)); Z = -T7(T) / l0[g] ** 7
        for c in W:
            if g in W[c]: Yc[c] += W[c][g] * Z
        del Z, T
    BMb.close(); src, pl, sg = BM[gc][b]; assert BM[gc][src][0] == b
    for c in W:
        Yc[c] *= SC[c]; np.save(f'{OUT}/{c}/Y_{b}.npy', Yc[c]); np.save(f'{OUT}/{c}/Y_{src}.npy', Pcong(pl, sg, Yc[c].T))
    norms[str(b)] = {c: float(np.linalg.norm(Yc[c])) for c in W}; norms[str(src)] = dict(norms[str(b)], paired_from=int(b)); log('block', list(map(int, keys[b])), json.dumps(norms[str(b)])); del Yc
F5 = {c: math.sqrt(sum(v[c] ** 2 for v in norms.values())) for c in W}
json.dump(dict(tag=TAG, x=[PX, PY], h=H, U1='U(1)-false', label='numeric FD h=0.02 9-pt', l0=l0[(0, 0)], blocks=norms, F5=F5, wall_s=time.time() - t00, maxrss_MiB=rss()), open(os.path.join(HERE, f'a102_hess_{TAG}.json'), 'w'), indent=1); log('DONE', json.dumps(F5))
