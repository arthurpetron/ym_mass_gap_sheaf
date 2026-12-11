"""A52: sub-disc plan for I_13..I_15.  For each sub-centre s = s_j +- pi/64 (half-interval I_{j,+-}, half-width d = pi/64), from the fresh st1_49 data:
g/2, R_max (Dop_00(R) = g/2, bisection), and for N in (32, 40) the R in (1.05 d, R_max) minimising Alias + Tail (A49 sec. 1 formulas, r = 1.05 d, exactly as pc49.py),
reported raw (sup units) and as the E-budget c8 (Alias + Tail), c8 = (pi/16)^2/8 (the I_j chord constant, unchanged).  rigorous* (float).  -> plan52.json"""
import json, math
H = '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18'
C0 = 0.715; WN2 = 4.111428885058031; c8 = (math.pi / 16) ** 2 / 8; d = math.pi / 64; r = 1.05 * d
def Dl(x, key, R): return sum(2 * (math.exp(q * R) - 1) * x[key][q] for q in range(1, 7))
def MR(S, R):
    bl = S['blocks']; b00 = S['b00']; g = S['l0'] - S['l1']; x0 = [b for b in bl if b['b'] == b00][0]; D00 = Dl(x0, 'nA', R)
    if D00 >= g / 2: return None, D00
    lam = S['l0'] - D00; Pb = (g / 2) / (g / 2 - D00); t2 = 0
    for x in bl:
        dop = Dl(x, 'nA', R); dF = Dl(x, 'fq', R); tau = x['op']; F7 = x['F7'] + dF * ((tau + dop) ** 7 - tau ** 7) / dop
        zz = F7 / lam ** 7 + ((1 + C0) * Pb if x['b'] == b00 else 0); t2 += zz * zz
    return WN2 * math.sqrt(t2), D00
def AT(M, R, N):
    xx = d / R; rho = r / R
    tail = M / R ** 2 * xx ** (N - 2) * (N * (N - 1) / (1 - xx) + 2 * N * xx / (1 - xx) ** 2 + 2 * xx ** 2 / (1 - xx) ** 3)
    alias = sum(k * (k - 1) * d ** (k - 2) * M / R ** k for k in range(2, N)) * rho ** N / (1 - rho ** N)
    return alias, tail
out = []; L = ['| sub-centre | s | l0 | l1 | g/2 | R_max | N | R | Dop_00(R) | M_R | Alias | Tail | c8(Alias+Tail) |', '|---|---|---|---|---|---|---|---|---|---|---|---|---|']
for j in (13, 14, 15):
    for sd in 'mp':
        tag = 'c%d%s' % (j, sd); S = json.load(open(H + '/st1_49_%s.json' % tag)); g = S['l0'] - S['l1']; x0 = [b for b in S['blocks'] if b['b'] == S['b00']][0]
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = 0.5 * (lo + hi); (lo, hi) = (mid, hi) if Dl(x0, 'nA', mid) < g / 2 else (lo, mid)
        Rmax = lo; rec = dict(tag=tag, j=j, side=sd, s=S['s'], l0=S['l0'], l1=S['l1'], gh=g / 2, Rmax=Rmax, d=d, r=r, plans={})
        for N in (32, 40):
            best = None; R = round(r + 0.0025, 4)
            while R < 0.995 * Rmax:
                M, D00 = MR(S, R)
                if M is not None:
                    a, t = AT(M, R, N)
                    if best is None or a + t < best['alias'] + best['tail']: best = dict(N=N, R=R, M_R=M, D00=D00, alias=a, tail=t, E=c8 * (a + t))
                R = round(R + 0.0025, 4)
            # A52 choice: back off from the optimum toward a safety margin D00 <= 0.9 g/2 if that costs < 1e-9 in E
            rec['plans'][N] = best
            b = best; L.append('| %s | %.5f | %.4f | %.4f | %.4f | %.4f | %d | %.4f | %.4f | %.3e | %.3e | %.3e | %.3e |' % (tag, S['s'], S['l0'], S['l1'], g / 2, Rmax, N, b['R'], b['D00'], b['M_R'], b['alias'], b['tail'], b['E']))
        out.append(rec)
json.dump(out, open(H + '/plan52.json', 'w'), indent=1); print('\n'.join(L))
