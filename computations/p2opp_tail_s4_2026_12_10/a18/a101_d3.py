"""A101 step 3 (a101_d3.py): third derivatives D000 = d0^3, D001 = d0^2 d1, D011 = d0 d1^2, D111 = d1^3 of the 5-block model Z5 = Z_b00 + Z_(+-1,+-1) at E0 = (3pi/4, 0), by central FD stencils (h = H3, error O(h^2)).
Same Z definitions as a99_y.py/a100_y.py (b00: Zb00 spectral; others Z_b = -T_b^7 / l0^7 with l0 = top eigenvalue of the b00 block at the SAME point), central pairing Z_{-b} = P_c Z_b^T P_c^T (proved A88).  Scratch /tmp/ym35/a101/E0/<comp>/Y_<b>.npy.  U(1)-false, numeric/rigorous* (float64) FD (5-block model only, NOT all-145)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
P = math.pi; PX, PY = 3 * P / 4, 0.0; H3 = float(os.environ.get('H3', '0.05')); OUT = '/tmp/ym35/a101/E0'
COMPS = ['D000', 'D001', 'D011', 'D111']
for c in COMPS: os.makedirs(f'{OUT}/{c}', exist_ok=True)
W = {'D000': {(2, 0): 1, (1, 0): -2, (-1, 0): 2, (-2, 0): -1}, 'D111': {(0, 2): 1, (0, 1): -2, (0, -1): 2, (0, -2): -1},
     'D001': {(1, 1): 1, (0, 1): -2, (-1, 1): 1, (1, -1): -1, (0, -1): 2, (-1, -1): -1}, 'D011': {(1, 1): 1, (1, 0): -2, (1, -1): 1, (-1, 1): -1, (-1, 0): 2, (-1, -1): -1}}
GRID = sorted(set(k for c in W for k in W[c]))
def pt(g, h): return (PX + g[0] * h, PY + g[1] * h)
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]
def Pcong(pl, sg, A):
    B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
def is_rep(b): k = keys[b]; return int(k[0]) > 0 or (int(k[0]) == 0 and int(k[1]) > 0)
def fin(Yd, h): return Yd / (2 * h ** 3)
# b00 pass at step H3 and (check) 2*H3
BM_, QH = stage(b00, OUT); l0 = {}; m0 = BM_.m; Yb = {c: np.zeros((m0, m0), complex) for c in COMPS}; Yb2 = {c: np.zeros((m0, m0), complex) for c in COMPS}
for g in GRID:
    T = Tof(BM_, QH, pt(g, H3)); Z, w, l = Zb00(T); l0[g] = l
    for c in COMPS:
        if g in W[c]: Yb[c] += W[c][g] * Z
    del Z, T
log('b00 pass h =', H3, 'done l0(0,0)=', l0.get((1, 1)))
for g in GRID:   # coarse step 2*H3 for b00 only (convergence check)
    T = Tof(BM_, QH, pt(g, 2 * H3)); Z, w, l = Zb00(T)
    for c in COMPS:
        if g in W[c]: Yb2[c] += W[c][g] * Z
    del Z, T
BM_.close(); norms = {}; conv = {}
for c in COMPS:
    Yb[c] = fin(Yb[c], H3); Yb2[c] = fin(Yb2[c], 2 * H3); np.save(f'{OUT}/{c}/Y_{b00}.npy', Yb[c]); norms.setdefault(str(b00), {})[c] = float(np.linalg.norm(Yb[c]))
    conv[c] = dict(F_h=float(np.linalg.norm(Yb[c])), F_2h=float(np.linalg.norm(Yb2[c])), rel_diff=float(np.linalg.norm(Yb[c] - Yb2[c]) / max(np.linalg.norm(Yb[c]), 1e-300)))
log('b00 conv check', json.dumps(conv)); del Yb, Yb2
def blockY(b):
    BMb, QHb = stage(b, OUT); m = sizes[b]; Yc = {c: np.zeros((m, m), complex) for c in COMPS}
    for g in GRID:
        T = Tof(BMb, QHb, pt(g, H3)); Z = -T7(T) / l0[g] ** 7
        for c in COMPS:
            if g in W[c]: Yc[c] += W[c][g] * Z
        del Z, T
    BMb.close(); return {c: fin(Yc[c], H3) for c in COMPS}
for b in [b for b in corner if is_rep(b)]:
    C = blockY(b); src, pl, sg = BM[gc][b]; assert BM[gc][src][0] == b
    for c in COMPS:
        np.save(f'{OUT}/{c}/Y_{b}.npy', C[c]); np.save(f'{OUT}/{c}/Y_{src}.npy', Pcong(*BM[gc][src][1:], C[c].T))
    norms[str(b)] = {c: float(np.linalg.norm(C[c])) for c in COMPS}; norms[str(src)] = dict(norms[str(b)], paired_from=int(b)); log('block', list(map(int, keys[b])), json.dumps(norms[str(b)])); del C
F5 = {c: math.sqrt(sum(v[c] ** 2 for v in norms.values())) for c in COMPS}
out = dict(point=[PX, PY], h=H3, U1='U(1)-false', label='numeric (FD h=%g, 5-block model)' % H3, blocks=norms, F5=F5, b00_conv=conv, wall_s=time.time() - t00, maxrss_MiB=rss())
json.dump(out, open(os.path.join(HERE, 'a101_d3.json'), 'w'), indent=1); log('DONE', json.dumps({k: out[k] for k in ('F5',)}))

