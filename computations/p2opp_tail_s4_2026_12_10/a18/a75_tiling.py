"""A75 Goal 2 (a75_tiling.py): Sub-Cell Single-FFT Lemma + large-tile design model + full-Delta_2D covering budget.  U(1)-false.
LEMMA (proved, elementary; A70 bilinear lemma on a sub-cell): let one 2D polydisc Cauchy-FFT about p_c certify
  S >= sup_{|x0|,|x1| <= d, psi} max(||d0^2 G'_poly(p_c+x)||, ||d1^2 G'_poly(p_c+x)||)   (d1^2 by W_X on the diagonal, else a second set of L_psi norms).
For any axis-parallel sub-square C of side h' inside the tile [p_c - d, p_c + d]^2 the A70 lemma on C gives
  lambda_min G'(t,psi) >= min_{corners of C} LB - EIG - 2 eta_2D - (h'^2/8)(S0 + S1) >= ... - (h'^2/4) S,
since the sup over C is <= the sup over the tile.  With an M x M subgrid, h' = 2d/M:  chord_sub = (h'^2/4) S = d^2 S / M^2  (M^2 smaller than the single-cell chord d^2 S).
Proof: the A70 lemma only uses the corner values of C and the second-derivative sup over C.  QED.
DESIGN MODEL (numeric): S(d; r, N) = core + noise + alias + tail, with
  core  = sum_{a>=2, a+b<=9} a(a-1) d^(a+b-2) c_ab,  c_ab = WN2 ||Zhat_ab||_F / r^(a+b) MEASURED at dm (A74; flat ~2-3 for k <= 9 -> true radius >> R_loc);
            exact-L_psi values used for the A74 EXS set (as in the A74 bound);
  noise = sum_{k=10..N} k(k-1) d^(k-2) nu / r^k  (DFT floor nu = A74 floor at k = 10..12);  alias = sum M_R R^-k kappa d^(k-2) a(a-1),  kappa = 1/(1-(r/R)^N)^2 - 1;
  tail  = M_R/R^2 sum_{a>=N or b>=N, a>=2} a(a-1) x^(a-2+b), x = d/R.   M_R, R = 0.95 R_loc_2D from the A75 Delta_2D map (local) -- R and M_R scaled per tile.
Cost model: FFT points = N^2/2 (+N), 12.3 s/point (A74: 2482.5 s / 202 points, block loop) + 7 min L_psi (diag) / +5 coefficients ~ +6 min (off-diagonal);
corner = k-dir build + 7-node warm ADMM + R=16 fiber ~ 10 min (A73/A75 logs; numeric estimate)."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
c = J('a74_cauchy2d_dm.json'); dmap = J('a75_delta_map.json'); fro = c['fro']; r74 = c['r0']; WN2 = 4.111428885058031
EX = {tuple(int(x) for x in k.strip('()').split(',')): v['sup_psi'] + v['herm_term'] for k, v in c['coefL'].items()}
def cab(a, b): return (EX[(a, b)] if (a, b) in EX else WN2 * fro[a][b]) / r74 ** (a + b)
nu = max(WN2 * fro[a][k - a] for k in (11, 12) for a in range(0, k + 1) if a < 20 and k - a < 20)
def tailsum(x, N):
    tot = 2.0 / (1 - x) ** 4; fin = sum(a * (a - 1) * x ** (a - 2 + b) for a in range(2, N) for b in range(N)); return max(tot - fin, 0.0)
def S_model(d, r, N, R, MR):
    core = sum(a * (a - 1) * d ** (a + b - 2) * cab(a, b) for a in range(2, 10) for b in range(0, 10) if a + b <= 9)
    noise = nu / r ** 2 * sum(k * (k - 1) * (d / r) ** (k - 2) for k in range(10, N + 1))
    kap = 1 / (1 - (r / R) ** N) ** 2 - 1; x = d / R
    alias = MR * kap / R ** 2 * (2.0 / (1 - x) ** 4 - tailsum(x, N))
    tail = MR / R ** 2 * tailsum(x, N)
    return dict(total=core + noise + alias + tail, core=core, noise=noise, alias=alias, tail=tail)
SEC_PT = 2482.54 / 202; LPSI = 7 * 60; LPSI_OFF = 6 * 60; CORNER_MIN = 10.0
def design(d, R, MR, S_goal_frac=1.10):
    best = None
    for N in range(16, 161, 4):
        for rf in [0.30 + 0.05 * i for i in range(14)]:
            r = d + rf * (R - d)
            if not d < r < R: continue
            s = S_model(d, r, N, R, MR)
            if s['total'] <= S_goal_frac * s['core'] + 2e-4:
                pts = N * N // 2 + N; cand = dict(d=d, h=2 * d, N=N, r=r, points=pts, S=s['total'], parts=s, fft_h_diag=(pts * SEC_PT + LPSI) / 3600, fft_h_off=(pts * SEC_PT + LPSI + LPSI_OFF) / 3600)
                if best is None or pts < best['points']: best = cand
        if best is not None: break
    return best
P = dmap['points']; ok = [p for p in P if not p['name'].startswith('ref')]
def MRR(p):
    m = p['Mz']['0.95']; return (m['R'], m['M_R']) if m else (None, None)
ref = [p for p in P if p['name'].startswith('ref')][0]; Rdm, MRdm = MRR(ref)
Rmin = min(MRR(p)[0] for p in ok if MRR(p)[0]); MRmax = max(MRR(p)[1] for p in ok if MRR(p)[1])
AREA = math.pi ** 2 / 4; PER = math.pi + math.pi / math.sqrt(2) * 2; FLOOR = 1.0e-6; CHORD_TGT = 4.0e-7
tables = {}
for lab, R, MR in (('interior (dm values)', Rdm, MRdm), ('worst-case (min R_loc, max M_R over survey)', Rmin, MRmax)):
    rows = []
    for d in (0.02, 0.03, 0.04, 0.05, 0.06):
        if not d < 0.95 * R: rows.append(dict(d=d, h=2 * d, feasible=False, reason='d >= 0.95 R')); continue
        ds = design(d, R, MR)
        if ds is None: rows.append(dict(d=d, h=2 * d, feasible=False, reason='no N <= 160 meets target')); continue
        S = ds['S']; M = max(1, math.ceil(math.sqrt(d * d * S / CHORD_TGT))); hsub = 2 * d / M; chord_sub = d * d * S / M ** 2
        ntile = math.ceil(AREA / (2 * d) ** 2 + PER / (2 * d) / 2 + 1); ndiag = math.ceil(math.pi / math.sqrt(2) / (2 * d) * 1.0)
        ncorner = math.ceil(AREA / hsub ** 2 + PER / hsub / 2 + 1)
        fft_h = ndiag * ds['fft_h_diag'] + (ntile - ndiag) * ds['fft_h_off']; corner_h = ncorner * CORNER_MIN / 60
        rows.append(dict(ds, feasible=True, M=M, h_sub=hsub, chord_single=d * d * S, chord_sub=chord_sub, tiles=ntile, diag_tiles=ndiag, corners=ncorner,
                         fft_hours=fft_h, corner_hours=corner_h, total_hours=fft_h + corner_h))
    tables[lab] = dict(R=R, M_R=MR, rows=rows)
out = dict(label='Sub-Cell Single-FFT Lemma: proved; design table / budget: numeric model', U1='U(1)-false', area=AREA, perimeter=PER, chord_target=CHORD_TGT, corner_floor_assumed=FLOOR,
           nu_floor=nu, sec_per_point=SEC_PT, corner_minutes=CORNER_MIN, check_A74=dict(d=0.02, r=r74, N=20, model=S_model(0.02, r74, 20, c['R'], c['M_R']), A74_S=c['S_d0sq']), tables=tables)
json.dump(out, open(os.path.join(HERE, 'a75_tiling.json'), 'w'), indent=1)
print('A74 check', json.dumps(out['check_A74']))
for lab, t in tables.items():
    print(lab, 'R', t['R'], 'M_R', t['M_R'])
    for x in t['rows']: print(' ', json.dumps({k: (round(v, 8) if isinstance(v, float) else v) for k, v in x.items() if k != 'parts'}))
