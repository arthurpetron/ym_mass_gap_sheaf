"""A117 (a117_cauchy.py): real-axis tightness probes for the Cauchy curvature route on C1 = [3pi/4, 3pi/4 + pi/64] x [0, pi/64] (psi = pi/2), centre c = (3pi/4, 0).
Second differences FD2_i(r) = (G'(c + r e_i) + G'(c - r e_i) - 2 G'(c)) / r^2 for r = pi/64, pi/32 along t0 and t1 (two new A117 builds at -pi/32), projected into the A116 C1 common P/Q basis,
PP/PQ/QQ norms Cholesky-certified (A115 lemma; rigorous* (float64) FOR THE FD MATRICES).  Real-axis proxy for the Cauchy sup: with F'(c) := (F(c+R) - F(c-R)) / 2R, the Taylor remainder
H(+-R) = F(c +- R) - F(c) -+ R F'(c) = (R^2/2) FD2(R) exactly, so the Cauchy bound 2R sup|H| / (R - delta)^3 evaluated on the real points only is (R/(R-delta))^3 ||FD2(R)||_B: a LOWER
estimate of the true Cauchy bound (complex points not computable with the real build).  Also: Richardson (4 FD2(s) - FD2(2s))/3, 4th-derivative scale 4 (FD2(2s) - FD2(s)) / s^2, odd part.
NUMERIC (for the sup / analyticity); U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a116_lib import *
S7 = '/tmp/ym35/a117'
C = {'00': (f'{S0}/G_00.bin', f'{S0}/n00/L.bin', 1.0), '10': (f'{S0}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 1.0), '01': (f'{S0}/G_01.bin', f'{S0}/n01/L.bin', 1.0), '11': (f'{S0}/G_11.bin', f'{S0}/n11/L.bin', 1.0)}
E, r = basis(C); out = dict(rank=r, centre=[3 * PI / 4, 0.0]); print('rank', r, mem(), flush=True)
PTS = {'d00': {-2: f'{S7}/G_m20.bin', -1: f'{S6}/G_m10.bin', 1: f'{S0}/G_10.bin', 2: f'{S1}/G_20.bin'}, 'd11': {-2: f'{S7}/G_0m2.bin', -1: f'{S6}/G_0m1.bin', 1: f'{S0}/G_01.bin', 2: f'{S1}/G_02.bin'}}
Gc = f'{S0}/G_00.bin'; res = {}
for dn, P_ in PTS.items():
    F1 = proj((ld(P_[1]) + ld(P_[-1]) - 2 * ld(Gc)) / s0 ** 2, E); F2 = proj((ld(P_[2]) + ld(P_[-2]) - 2 * ld(Gc)) / (2 * s0) ** 2, E); gc.collect()
    O1 = proj((ld(P_[1]) - ld(P_[-1])) / (2 * s0), E); gc.collect()
    rec = dict(FD2_s=blk(F1, r), FD2_2s=blk(F2, r), rich=blk((4 * F1 - F2) / 3, r), d4_scale=blk(4 * (F2 - F1) / s0 ** 2, r), first_central=blk(O1, r)); del O1
    rec['ratio_2s_over_s'] = {b: rec['FD2_2s'][b] / rec['FD2_s'][b] for b in rec['FD2_s']}
    for R_, nmR in ((s0, 's'), (2 * s0, '2s')):
        for dl, nmd in ((0.5 * s0, 's/2'), (s0, 's')):
            if R_ > dl: rec[f'cauchy_realproxy_R={nmR}_delta={nmd}'] = {b: (R_ / (R_ - dl)) ** 3 * rec['FD2_' + nmR][b] for b in rec['FD2_s']}
    res[dn] = rec; del F1, F2; gc.collect(); print(dn, json.dumps(rec), round(time.time() - t00), mem(), flush=True)
out['probes'] = res
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
c1 = json.load(open(os.path.join(HERE, 'a116_c1.json')))['res']['True|0.95']; m, Lam = c1['m'], c1['Lam']; plug = {}
for key in [k for k in res['d00'] if k.startswith('cauchy_realproxy')] + ['FD2_s', 'FD2_2s', 'rich']:
    e = {b: s0 * s0 / 8 * (res['d00'][key][b] + res['d11'][key][b]) for b in ('PP', 'PQ', 'QQ')}; plug[key] = dict(E=e, surplus=sur(m, Lam, e))
out['C1_surplus_with'] = dict(m=m, Lam=Lam, models=plug); print(json.dumps(plug), flush=True)
finish(out, 'a117_cauchy.json')
