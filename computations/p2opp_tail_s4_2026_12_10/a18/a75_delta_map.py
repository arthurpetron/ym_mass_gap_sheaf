"""A75 Goal 1 (a75_delta_map.py): global Delta_2D survey of the 2D harmonic transfer data (A61 A2d.bin, 85 harmonics) on the minimal fundamental domain
Delta_2D = {0 <= t1 <= t0, t0 + t1 <= pi}.  At each point t: T(t) = sum_q A_q e^{i q.t} blockwise (exact same harmonic sum, hermitisation, nu_q / D2op data and
M_Z / M_R formula as the CENTER step of a74_cauchy2d_fast.py, no FFT):  l0, l1 (top two eigenvalues of the (0,0) block), g00 = l0 - l1,
R_loc_2D(t) = sup{R : 2 D2op_00(R) < g00} (bisection), M_R(t) at R = f R_loc_2D for f = 0.90, 0.95, worst block of the M_Z sum, max_{b != 00} ||T_b|| / l0 (Perron dominance),
nu_q shell summary (t-independent: ||A_q|| does not depend on t).  rigorous* (float) for the per-point numbers, U(1)-false.
usage: a75_delta_map.py  (env DATA25/BTAG only for the common imports)."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import common25 as C25
C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time(); pi = math.pi
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nb = len(keys); b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
PTS = [('V(0,0)', 0, 0), ('V(pi,0)', pi, 0), ('V(pi/2,pi/2)', pi / 2, pi / 2),
       ('E0(pi/4,0)', pi / 4, 0), ('E0(pi/2,0)', pi / 2, 0), ('E0(3pi/4,0)', 3 * pi / 4, 0),
       ('Ed(pi/8,pi/8)', pi / 8, pi / 8), ('Ed(pi/4,pi/4)=p1', pi / 4, pi / 4), ('Ed(3pi/8,3pi/8)', 3 * pi / 8, 3 * pi / 8),
       ('Ea(3pi/4,pi/4)', 3 * pi / 4, pi / 4), ('Ea(5pi/8,3pi/8)', 5 * pi / 8, 3 * pi / 8),
       ('I(pi/2,pi/4)', pi / 2, pi / 4), ('I(pi/2,pi/8)', pi / 2, pi / 8), ('I(3pi/8,pi/8)', 3 * pi / 8, pi / 8), ('I(5pi/8,pi/8)', 5 * pi / 8, pi / 8),
       ('ref dm', pi / 4 + 0.02, pi / 4 + 0.02)]
nu2d = [None] * nb
def D2op(b, R): return sum(math.expm1(k * R) * a for k, a, f in nu2d[b])
def D2F(b, R): return sum(math.expm1(k * R) * f for k, a, f in nu2d[b])
def bis(f, lo=0.0, hi=3.0):
    for _ in range(80):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
res_ = []
GRP = 8; CEN = {}
for g0 in range(0, len(PTS), GRP):
    grp = PTS[g0:g0 + GRP]; tg = time.time()
    for name, T0, T1 in grp: CEN[name] = ([], [0.0])
    for b in range(nb):
        m = sizes[b]; Ts = [np.zeros((m, m), complex) for _ in grp]; h2 = []
        for q, r, gi in harm_list(b):
            q = tuple(q); A = image(gi, r, b)
            for Tq, (name, T0, T1) in zip(Ts, grp): Tq += A * np.exp(1j * (q[0] * T0 + q[1] * T1))
            if nu2d[b] is None and q != (0, 0):
                src_ = BM[gi][b][0]
                a_op = op00rep[REPS[r]] if (b == b00 and src_ == b00) else min(float(np.linalg.norm(A)), float(np.sqrt(np.abs(A).sum(0).max() * np.abs(A).sum(1).max())))
                h2.append((abs(q[0]) + abs(q[1]), a_op, float(np.linalg.norm(A))))
            del A
        if nu2d[b] is None: nu2d[b] = h2
        for i, (name, T0, T1) in enumerate(grp):
            T = Ts[i]; Ts[i] = None; cl, hh = CEN[name]; hh[0] = max(hh[0], float(np.abs(T - T.conj().T).max())); T = 0.5 * (T + T.conj().T); w = np.linalg.eigvalsh(T); del T
            cl.append(dict(b=b, m=m, op=float(np.abs(w).max()), F7=float(np.sqrt(np.sum(np.abs(w) ** 14))), l0=float(w[-1]), l1=float(w[-2]) if m > 1 else -1e9))
        del Ts
    log('group', g0, 'done', round(time.time() - tg, 1))
for name, T0, T1 in PTS:
    tp = time.time(); cen, hh = CEN[name]; herm = hh[0]
    l0, l1 = cen[b00]['l0'], cen[b00]['l1']; g = l0 - l1
    Rloc2 = bis(lambda R: 2 * D2op(b00, R) < g) if g > 0 else 0.0
    dom = max((x['op'] / l0, x['b']) for x in cen if x['b'] != b00); negdom = abs(min(x['l0'] if x['b'] == b00 else 1e9 for x in cen))
    def Mz(R):
        d00 = D2op(b00, R)
        if not d00 < g / 2: return None
        lam_lo = l0 - d00; Pb = (g / 2) / (g / 2 - d00); tot2 = 0.0; worst = (0, None)
        for x in cen:
            dop = D2op(x['b'], R); dF = D2F(x['b'], R); tau = x['op']; F7 = x['F7'] + (dF * ((tau + dop) ** 7 - tau ** 7) / dop if dop > 0 else 0.0)
            zz = F7 / lam_lo ** 7 + ((1 + C0c) * Pb if x['b'] == b00 else 0.0); tot2 += zz * zz; worst = max(worst, (zz, x['b']))
        return dict(R=R, M_Z=math.sqrt(tot2), M_R=WN2 * math.sqrt(tot2), D00=d00, lam_lo=lam_lo, Pb=Pb, worst_block=worst[1], worst_zz=worst[0], worst_m=sizes[worst[1]])
    rec = dict(name=name, t=[T0, T1], l0=l0, l1=l1, g00=g, Rloc_2D=Rloc2, herm_err=herm, max_op_other_over_l0=dom[0], argmax_other_block=dom[1], argmax_other_m=sizes[dom[1]],
               l0_second_block=max((x['l0'], x['b']) for x in cen if x['b'] != b00), Mz={str(f): Mz(f * Rloc2) for f in (0.90, 0.95)}, wall_s=round(time.time() - tp, 1))
    res_.append(rec); log('PT', json.dumps(dict(name=name, l0=l0, l1=l1, g00=g, Rloc=Rloc2, MR95=(rec['Mz']['0.95'] or {}).get('M_R'), MR90=(rec['Mz']['0.9'] or {}).get('M_R'), dom=dom[0], herm=herm)))
shell = {}
for k, a, f in nu2d[b00]: shell[k] = shell.get(k, 0.0) + a
nu_tot = {}
for b in range(nb):
    for k, a, f in nu2d[b]: nu_tot[k] = max(nu_tot.get(k, 0.0), a)
ok = [x for x in res_ if not x['name'].startswith('ref')]
summ = dict(min_Rloc=min((x['Rloc_2D'], x['name']) for x in ok), max_Rloc=max((x['Rloc_2D'], x['name']) for x in ok),
            min_g00=min((x['g00'], x['name']) for x in ok), max_g00=max((x['g00'], x['name']) for x in ok),
            max_MR95=max(((x['Mz']['0.95'] or {}).get('M_R', float('inf')), x['name']) for x in ok), min_MR95=min(((x['Mz']['0.95'] or {}).get('M_R', float('inf')), x['name']) for x in ok),
            max_dom=max((x['max_op_other_over_l0'], x['name']) for x in ok))
r_ = resource.getrusage(resource.RUSAGE_SELF)
out = dict(label='rigorous* (float) per point (l0, l1, g00, Rloc_2D, M_R); sampled survey, NOT a sup/inf certificate over Delta_2D', U1='U(1)-false',
           domain='Delta_2D = {0 <= t1 <= t0, t0+t1 <= pi}', points=res_, summary=summ, nu00_shell_op=shell, nu_shell_max_over_blocks=nu_tot,
           maxrss_MiB=r_.ru_maxrss / 1024, cpu_s=r_.ru_utime, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(HERE, 'a75_delta_map.json'), 'w'), indent=1); log('SUMMARY', json.dumps(summ))
