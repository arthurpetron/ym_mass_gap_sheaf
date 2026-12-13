"""A102 step 1 (a104_d3.py): ALL-145 third derivatives at r4 = (7pi/8, pi/16): D000 = d0^3, D001 = d0^2 d1, D011 = d0 d1^2, D111 = d1^3, central FD h = 0.05 (O(h^2)) of the Z-blocks;
(i) coherent 13-block model (b00 + (+-1,+-1) + |b|inf = 2) Y files saved to /tmp/ym35/a104/r4d3/<comp>/Y_<b>.npy (partner -b by the proved central pairing Z_{-b} = P_c Z_b^T P_c^T);
(ii) D111 also at step 2h (reusing the +-2h nodes, 2 extra nodes (0,+-4)h) -> comps D111_2h and Richardson D111_R = (4 D111_h - D111_2h)/3 for FD-error quantification (all 13 blocks AND the tail);
(iii) Frobenius norms ||d^3 Z_b||_F of the 132 blocks |b|inf>=3 (one per pair, x2) for all comps.  Same Z definitions as a99_y.py/a100_y.py/a101_d3.py.  U(1)-false, rigorous* (float64) FD-level."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
P = math.pi; PX, PY = 7 * P / 8, P / 16; H3 = 0.05; OUT = '/tmp/ym35/a104/r4d3'
W = {'D000': {(2, 0): 1, (1, 0): -2, (-1, 0): 2, (-2, 0): -1}, 'D111': {(0, 2): 1, (0, 1): -2, (0, -1): 2, (0, -2): -1},
     'D001': {(1, 1): 1, (0, 1): -2, (-1, 1): 1, (1, -1): -1, (0, -1): 2, (-1, -1): -1}, 'D011': {(1, 1): 1, (1, 0): -2, (1, -1): 1, (-1, 1): -1, (-1, 0): 2, (-1, -1): -1},
     'D111_2h': {(0, 4): 1, (0, 2): -2, (0, -2): 2, (0, -4): -1}}
HS = {c: H3 for c in W}; HS['D111_2h'] = 2 * H3; CO = list(W) + ['D111_R']
for c in CO: os.makedirs(f'{OUT}/{c}', exist_ok=True)
GRID = sorted(set(k for c in W for k in W[c]))
def pt(g): return (PX + g[0] * H3, PY + g[1] * H3)
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]
binf = {b: max(abs(int(keys[b][0])), abs(int(keys[b][1]))) for b in range(nb)}
def Pcong(pl, sg, A):
    B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
def is_rep(b): k = keys[b]; return int(k[0]) > 0 or (int(k[0]) == 0 and int(k[1]) > 0)
def fincomp(Yc):
    C = {c: Yc[c] / (2 * HS[c] ** 3) for c in W}; C['D111_R'] = (4 * C['D111'] - C['D111_2h']) / 3; return C
BM_, QH = stage(b00, OUT); l0 = {}; m0 = BM_.m; Yb = {c: np.zeros((m0, m0), complex) for c in W}
for g in GRID:
    T = Tof(BM_, QH, pt(g)); Z, w, l = Zb00(T); l0[g] = l
    for c in W:
        if g in W[c]: Yb[c] += W[c][g] * Z
    del Z, T
BM_.close(); C = fincomp(Yb); del Yb; norms = {}
for c in CO: np.save(f'{OUT}/{c}/Y_{b00}.npy', C[c])
norms[str(b00)] = {c: float(np.linalg.norm(C[c])) for c in CO}; log('b00 done l0', l0[(0, 0)] if (0, 0) in l0 else None, json.dumps(norms[str(b00)])); del C
def blockY(b):
    BMb, QHb = stage(b, OUT); m = sizes[b]; Yc = {c: np.zeros((m, m), complex) for c in W}
    for g in GRID:
        T = Tof(BMb, QHb, pt(g)); Z = -T7(T) / l0[g] ** 7
        for c in W:
            if g in W[c]: Yc[c] += W[c][g] * Z
        del Z, T
    BMb.close(); return fincomp(Yc)
corner = [b for b in range(nb) if abs(int(keys[b][0])) == 1 and abs(int(keys[b][1])) == 1]
for b in [b for b in corner if is_rep(b)] + [b for b in range(nb) if binf[b] == 2 and is_rep(b)]:
    C = blockY(b); src, pl, sg = BM[gc][b]; assert BM[gc][src][0] == b
    for c in CO: np.save(f'{OUT}/{c}/Y_{b}.npy', C[c]); np.save(f'{OUT}/{c}/Y_{src}.npy', Pcong(pl, sg, C[c].T))
    norms[str(b)] = {c: float(np.linalg.norm(C[c])) for c in CO}; norms[str(src)] = dict(norms[str(b)], paired_from=int(b)); log('block', list(map(int, keys[b])), json.dumps(norms[str(b)])); del C
json.dump(dict(blocks=norms), open(os.path.join(HERE, 'a104_d3_main.json'), 'w'), indent=1)
shellN = {}
for b in range(nb):
    if binf[b] >= 3 and is_rep(b):
        C = blockY(b); d = shellN.setdefault(binf[b], dict(n_pairs=0, **{c: 0.0 for c in CO})); d['n_pairs'] += 1
        for c in CO: d[c] += 2 * float(np.linalg.norm(C[c])) ** 2
        del C
        if b == max(bb for bb in range(nb) if binf[bb] == binf[b]): log('shell', binf[b], json.dumps(d))
F13 = {c: math.sqrt(sum(v[c] ** 2 for v in norms.values())) for c in CO}
ge = {c: math.sqrt(sum(d[c] for d in shellN.values())) for c in CO}; CF = 0.27959
out = dict(point=[PX, PY], h=H3, U1='U(1)-false', label='rigorous* (float64) FD h=0.05 (+2h/Richardson check on D111)', blocks13=norms, F13=F13,
           rest132=dict(F_by_shell={str(s): {c: math.sqrt(d[c]) for c in CO} for s, d in shellN.items()}, F_ge3=ge, cop_bound_CF_rest={c: CF * ge[c] for c in CO}, CF_rest=CF, n_pairs=sum(d['n_pairs'] for d in shellN.values())),
           l0={str(g): v for g, v in l0.items()}, wall_s=time.time() - t00, maxrss_MiB=rss())
json.dump(out, open(os.path.join(HERE, 'a104_d3.json'), 'w'), indent=1); log('DONE', json.dumps({k: out[k] for k in ('F13',)}), json.dumps(out['rest132']['F_ge3']))
