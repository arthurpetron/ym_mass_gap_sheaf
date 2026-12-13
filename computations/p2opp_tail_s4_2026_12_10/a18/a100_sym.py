"""A100 Goal 1 (a100_sym.py): exact D4 / central-pairing / N=304 torus orbit structure of the 8 blocks with |b|_inf = 2 (and shell census 1+4+8+132).  U(1)-false.
Same proved algebra as A99 a99_sym.py: T_{b'}(f_g x) = P_g T_src(x) P_g^T (src = BM[g][b'][0]), T_b(x+(pi,pi)) = T_b(x), T_b(-x) = T_b(x)^T, T_{-b}(x) = P_c T_b(x)^T P_c^T; l0 D4-invariant => same for Z_b = -T_b^7/l0^7.
Also Y-level check of the central pairing on the A99 stored Y files (63 vs 81, 64 vs 80 at E0, Hessian components Y0,Y1,Y01)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
x = (0.73, 0.41); pi = math.pi; N = 304
binf = {b: max(abs(int(keys[b][0])), abs(int(keys[b][1]))) for b in range(nb)}
census = {s: sum(1 for b in binf if binf[b] == s) for s in range(9)}; sh2 = [b for b in range(nb) if binf[b] == 2]
res = dict(x=list(x), census=census, census_sum=sum(census.values()), census_ok=(census[0] == 1 and census[1] == 4 and census[2] == 8 and sum(census[s] for s in range(3, 9)) == 132 and sum(census.values()) == 145),
           shell2=[dict(b=b, key=list(map(int, keys[b])), m=sizes[b]) for b in sh2])
log('census', json.dumps(census), 'ok', res['census_ok'])
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]
def Tdir(b, y):
    m = sizes[b]; T = np.zeros((m, m), complex)
    for q, r, gi in harm_list(b): T += np.exp(1j * (q[0] * y[0] + q[1] * y[1])) * image(gi, r, b)
    return T
def Pcong(pl, sg, A):
    B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
# orbit decomposition on the shell (BM[g][b'] = (src, pl, sg): block b' = g . src)
orb = []; seen = set()
for b in sh2:
    if b in seen: continue
    O = sorted(set(BM[gi][b][0] for gi in range(8))); seen.update(O)
    stab = [gi for gi in range(8) if BM[gi][b][0] == b]
    pair = BM[gc][b][0]
    orb.append(dict(rep=list(map(int, keys[b])), size=len(O), members=[list(map(int, keys[c])) for c in O], m=sizes[b], stab_order=len(stab), stab_f_e=[list(map(int, GL[gi][2]((1, 2)))) for gi in stab], orbit_stabilizer_ok=(len(O) * len(stab) == 8)))
res['orbits'] = orb; res['central_pairing'] = {str(list(map(int, keys[b]))): list(map(int, keys[BM[gc][b][0]])) for b in sh2}; res['g_central_f_e'] = list(map(int, GL[gc][2]((1, 2))))
log('orbits', json.dumps(orb)); log('central pairing', json.dumps(res['central_pairing']))
t0 = time.time(); Tb = {b: Tdir(b, x) for b in sh2}; log('T at x, 8 shell-2 blocks sec', time.time() - t0)
res['herm_defect'] = {str(list(map(int, keys[b]))): float(np.abs(Tb[b] - Tb[b].conj().T).max() / np.abs(Tb[b]).max()) for b in sh2}
worst = 0.0; rows = []
for gi in range(8):
    f = GL[gi][2]; fx = f(x)
    for tgt in ((2, 2), (2, 0)):
        bp = kid[tgt]; src, pl, sg = BM[gi][bp]
        lhs = Tdir(bp, fx); rhs = Pcong(pl, sg, Tb[src]); e = float(np.abs(lhs - rhs).max() / np.abs(lhs).max())
        rows.append(dict(g=gi, target=list(tgt), src=list(map(int, keys[src])), rel_T_defect=e)); worst = max(worst, e)
    log('g', gi, 'worst so far', worst)
res['rows'] = rows; res['worst_D4_T_rel'] = worst
rr = []
for b in sh2:
    sh = Tdir(b, (x[0] + pi, x[1] + pi)); Tm = Tdir(b, (-x[0], -x[1])); src, pl, sg = BM[gc][b]
    rr.append(dict(block=list(map(int, keys[b])), shift_pi_pi=float(np.abs(sh - Tb[b]).max() / np.abs(Tb[b]).max()), negx_vs_transpose=float(np.abs(Tm - Tb[b].T).max() / np.abs(Tm).max()), negx_vs_conj=float(np.abs(Tm - Tb[b].conj()).max() / np.abs(Tm).max()),
                  pairing_T=float(np.abs(Tb[b] - Pcong(*BM[gc][b][1:], Tb[src].T)).max() / np.abs(Tb[b]).max())))
res['block_checks'] = rr; res['worst_shift'] = max(r['shift_pi_pi'] for r in rr); res['worst_negx_transpose'] = max(r['negx_vs_transpose'] for r in rr); res['worst_pairing_T'] = max(r['pairing_T'] for r in rr); log('checks', json.dumps(rr))
BM0, QH0 = stage(b00, '/tmp/ym35/a100'); l0x = Zb00(Tof(BM0, QH0, x))[2]; zrows = []
for gi in range(8):
    f = GL[gi][2]; fx = f(x); l0f = Zb00(Tof(BM0, QH0, fx))[2]
    for tgt in ((2, 2), (2, 0)):
        bp = kid[tgt]; src, pl, sg = BM[gi][bp]; Zl = -T7(Tdir(bp, fx)) / l0f ** 7; Zr = Pcong(pl, sg, -T7(Tb[src]) / l0x ** 7); zrows.append(dict(g=gi, target=list(tgt), dl0=abs(l0f - l0x), rel_Z_defect=float(np.abs(Zl - Zr).max() / np.abs(Zl).max())))
BM0.close(); res['Z_rows'] = zrows; res['worst_Z_rel'] = max(r['rel_Z_defect'] for r in zrows); res['worst_dl0'] = max(r['dl0'] for r in zrows); log('worst Z', res['worst_Z_rel'], 'dl0', res['worst_dl0'])
zp = []
for b in sh2:
    src, pl, sg = BM[gc][b]; Zb = -T7(Tb[b]) / l0x ** 7; Zs = -T7(Tb[src]) / l0x ** 7; zp.append(float(np.abs(Zb - Pcong(pl, sg, Zs.T)).max() / np.abs(Zb).max()))
res['pairing_Z_rel'] = zp; res['worst_pairing_Z'] = max(zp)
# Y-level pairing on A99 stored (b00+4 corner) E0 Hessians
yp = {}
for comp in ('Y0', 'Y1', 'Y01'):
    for b in corner:
        src, pl, sg = BM[gc][b]; A = np.load(f'/tmp/ym35/a99/E0/{comp}/Y_{b}.npy'); B = np.load(f'/tmp/ym35/a99/E0/{comp}/Y_{src}.npy'); yp[f'{comp}_{list(map(int, keys[b]))}'] = float(np.abs(A - Pcong(pl, sg, B.T)).max() / np.abs(A).max())
res['Y_pairing_corner_E0'] = yp; res['worst_Y_pairing_corner'] = max(yp.values()); log('Y pairing', json.dumps(yp))
# N=304 torus orbit counts for each shell-2 orbit rep: stabilizer + translation (pi,pi) [+ negation]
def orbits(stab, neg):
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
for o in orb:
    b = kid[tuple(o['rep'])]; stab = [gi for gi in range(8) if BM[gi][b][0] == b]
    o['torus_orbits_stab_trans'] = orbits(stab, False); o['torus_orbits_stab_trans_conj'] = orbits(stab, True)
    log('orbit', o['rep'], o['torus_orbits_stab_trans'], o['torus_orbits_stab_trans_conj'])
res['torus_points'] = N * N; res['delta2d_points'] = 5929; res['maxrss_MiB'] = rss(); res['wall_s'] = time.time() - t00
json.dump(res, open(os.path.join(HERE, 'a100_sym.json'), 'w'), indent=1); log('DONE', json.dumps({k: v for k, v in res.items() if k in ('worst_D4_T_rel', 'worst_Z_rel', 'worst_shift', 'worst_negx_transpose', 'worst_pairing_T', 'worst_pairing_Z', 'worst_Y_pairing_corner', 'census_ok')}))
