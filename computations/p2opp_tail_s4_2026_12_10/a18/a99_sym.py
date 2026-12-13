"""A99 Goal 2a (a99_sym.py): D4 / translation / transpose / conjugation symmetry of the four (+-1,+-1) blocks.  U(1)-false.
Algebra (proved, by construction of the A56/A62 block maps): A_{g q}[b'] = P_g A_q[g^{-1} b'] P_g^T (P_g signed permutation, BM[gi][b'] = (src = g^{-1}b', pl, sg)), f_g orthogonal =>
  T_{b'}(f_g x) = P_g T_{src}(x) P_g^T  (all x),  T_b(x + (pi,pi)) = T_b(x) (all q have q0+q1 even),  T_b(-x) = T_b(x)^T = conj T_b(x) (A_{-q} = A_q^T, A_q real),  T_{-b}(x) = P_c T_b(x)^T P_c^T (A88).
l0(x) = top eigenvalue of T_b00(x) is D4-invariant, hence Z_{b'}(f_g x) = P_g Z_{src}(x) P_g^T for Z_b = -T_b^7/l0^7.  Verified numerically at x = (0.73, 0.41); orbit structure of the 4 corner blocks; fundamental-domain size on the N=304 grid."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
x = (0.73, 0.41); pi = math.pi
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]
def Tdir(b, y):
    m = sizes[b]; T = np.zeros((m, m), complex)
    for q, r, gi in harm_list(b): T += np.exp(1j * (q[0] * y[0] + q[1] * y[1])) * image(gi, r, b)
    return T
def Pcong(src, pl, sg, A):
    B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
res = dict(x=list(x), corner=[list(map(int, keys[b])) for b in corner]); rows = []
perm = []
for gi in range(8):
    f = GL[gi][2]; mp = {tuple(map(int, keys[b])): tuple(map(int, keys[BM[gi][b][0]])) for b in corner}; perm.append(dict(g=gi, f_e=list(f((1, 2))), src_of=str(mp)))
res['block_perm_src_of_target'] = perm
log('perm', json.dumps(perm))
t0 = time.time(); Tb = {b: Tdir(b, x) for b in corner}; log('T at x (4 corner blocks) sec', time.time() - t0)
res['herm_defect'] = {str(keys[b]): float(np.abs(Tb[b] - Tb[b].conj().T).max()) for b in corner}
worst = 0.0
for gi in range(8):
    f = GL[gi][2]; fx = f(x)
    for tgt in ((1, 1), (1, -1)):
        bp = kid[tgt]; src, pl, sg = BM[gi][bp]
        if src not in Tb: raise SystemExit('src not a corner block')
        lhs = Tdir(bp, fx); rhs = Pcong(src, pl, sg, Tb[src]); e = float(np.abs(lhs - rhs).max() / np.abs(lhs).max())
        lhs2 = Tdir(bp, (fx[0] + pi, fx[1] + pi)); e2 = float(np.abs(lhs2 - lhs).max() / np.abs(lhs).max())
        rows.append(dict(g=gi, target=list(tgt), src=list(map(int, keys[src])), rel_T_defect=e, rel_shift_defect=e2)); worst = max(worst, e, e2)
    log('g', gi, 'worst so far', worst)
res['rows'] = rows; res['worst_T_rel'] = worst
rr = []
for b in corner:
    Tm = Tdir(b, (-x[0], -x[1])); rr.append(dict(block=list(map(int, keys[b])), negx_vs_transpose=float(np.abs(Tm - Tb[b].T).max() / np.abs(Tm).max()), negx_vs_conj=float(np.abs(Tm - Tb[b].conj()).max() / np.abs(Tm).max())))
    src, pl, sg = BM[gc][b]; rr[-1]['pair_minus_b_P_T_PT'] = float(np.abs(Tb[src] - Pcong(src, pl, sg, Tb[b].T)).max() / np.abs(Tb[src]).max())
res['neg_conj_transpose'] = rr; log('neg/conj', json.dumps(rr))
BM0, QH0 = stage(b00, '/tmp/ym35/a99'); l0x = Zb00(Tof(BM0, QH0, x))[2]; zrows = []
for gi in range(8):
    f = GL[gi][2]; fx = f(x); l0f = Zb00(Tof(BM0, QH0, fx))[2]; bp = kid[(1, -1)]; src, pl, sg = BM[gi][bp]
    Zl = -T7(Tdir(bp, fx)) / l0f ** 7; Zr = Pcong(src, pl, sg, -T7(Tb[src]) / l0x ** 7); zrows.append(dict(g=gi, fx=list(fx), dl0=abs(l0f - l0x), rel_Z_defect=float(np.abs(Zl - Zr).max() / np.abs(Zl).max())))
res['Z_rows'] = zrows; res['worst_Z_rel'] = max(r['rel_Z_defect'] for r in zrows); res['worst_dl0'] = max(r['dl0'] for r in zrows); BM0.close()
N = 304; b11 = kid[(1, 1)]; stab = [gi for gi in range(8) if BM[gi][b11][0] == b11]; res['stab_of_11'] = stab; res['stab_f_e'] = [list(GL[gi][2]((1, 2))) for gi in stab]
def orbits(neg):
    seen = np.zeros((N, N), bool); cnt = 0
    for a in range(N):
        for c in range(N):
            if seen[a, c]: continue
            cnt += 1; st = [(a, c)]; seen[a, c] = True
            while st:
                u, v = st.pop(); nb_ = []
                for gi in stab:
                    p, q = GL[gi][2]((u, v)); nb_.append((p % N, q % N))
                nb_.append(((u + N // 2) % N, (v + N // 2) % N))
                if neg: nb_.append(((-u) % N, (-v) % N))
                for w in nb_:
                    if not seen[w]: seen[w] = True; st.append(w)
    return cnt
res['orbits_11_stab_trans'] = orbits(False); res['orbits_11_stab_trans_conj'] = orbits(True); res['delta2d_points'] = 5929; res['torus_points'] = N * N
res['maxrss_MiB'] = rss(); res['wall_s'] = time.time() - t00
json.dump(res, open(os.path.join(HERE, 'a99_sym.json'), 'w'), indent=1); log('DONE', json.dumps({k: v for k, v in res.items() if k not in ('rows', 'Z_rows', 'block_perm_src_of_target')}))
