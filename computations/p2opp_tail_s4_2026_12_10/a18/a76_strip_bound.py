"""A76 Goal 2 (a76_strip_bound.py): real-strip / tube / Bernstein-ellipse analyticity bound vs the A75 polydisc covering.  U(1)-false.
LEMMA A (tube cover; proved, elementary).  T(z) = sum_q A_q e^{i q.z} with |e^{i q.w} - 1| <= e^{|q|_1 |w|_inf} - 1, so the A75 perturbation bound
  ||T(x + w) - T(x)|| <= D2op(|w|_inf)  holds for ANY complex w with |w|_inf <= R, around ANY real base point x (it is the same function for strip and polydisc).
  If x_j is a real grid of sup-spacing 2s covering a real box B, then tube(B, eta) = {x + w : x in B, |w|_inf <= eta} is contained in U_j polydisc(x_j, s + eta).
  Hence if s + eta <= 0.95 R_loc_2D(x_j) for all j, G'_poly is analytic on tube(B, eta) and ||G'_poly|| <= max_j M_R95(x_j) there.  In particular the real
  half-width d of B is NOT limited by R_loc (the A75 constraint d < R is an artefact of centring one polydisc at p_c); only eta + s is.
LEMMA B (Bernstein ellipse in a tube; proved).  The ellipse E with foci +-d and semi-minor axis b (semi-major a = sqrt(d^2 + b^2), rho = (a + b)/d) lies within
  distance b of [-d, d]:  for u = a cos th, v = b sin th: if |u| <= d the distance is |v| <= b; otherwise the distance to the endpoint is
  sqrt((a c - d)^2 + b^2 (1 - c^2)) = a - d c <= a - d^2/a = b^2/a < b  (c = |cos th| >= d/a, using a^2 = d^2 + b^2).  QED.  So E_b x E_b (b = eta) is in tube(B, eta).
STANDARD (Trefethen ATAP Thms 8.1/8.2, Banach-valued): f analytic in E_rho x E_rho, ||f|| <= M  =>  |a_jk| <= 4 M rho^{-j-k}; tensor Chebyshev interpolation
  error <= 2 x truncation; max_{[-1,1]} |T_j''| = j^2 (j^2 - 1)/3.  => sup_B ||d0^2 (f - p_N)|| <= (2/d^2) sum_{(j,k) not in [0,N]^2} 4 M rho^{-j-k} j^2 (j^2-1)/3.
  Periodic (global torus) analogue: f analytic in |Im z_i| <= eta, ||f|| <= M  =>  |c_k| <= M e^{-|k|_1 eta}; sup ||d0^2 (f - I_N f)|| <= 2 sum_{outside} k0^2 M e^{-|k|_1 eta}.
SIZING (numeric model): core curvature S_core from the A74 dm Taylor data (A75 S_model core term; extrapolated in d, model only); tail target 2e-4 (as A75);
  cost 12.3 s per solved point (A74), +7 min L_psi (+6 min off-diagonal); corner cost from the A76 measured logs (k-build, R=16 fiber, ADMM node)."""
import json, math, os, glob
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
src = open(os.path.join(HERE, 'a75_tiling.py')).read().split('SEC_PT =')[0]; ns = {'__file__': os.path.join(HERE, 'a75_tiling.py')}; exec(src, ns)
S_model, cab = ns['S_model'], ns['cab']
def S_core(d): return sum(a * (a - 1) * d ** (a + b - 2) * cab(a, b) for a in range(2, 10) for b in range(0, 10) if a + b <= 9)
dmap = J('a75_delta_map.json'); P = [p for p in dmap['points'] if not p['name'].startswith('ref')]
SEC_PT = 2482.54 / 202; LPSI = 7 * 60; LPSI_OFF = 6 * 60; AREA = math.pi ** 2 / 4; PER = math.pi + math.pi / math.sqrt(2) * 2; TAIL = 2.0e-4; CHORD_TGT = 4.0e-7
A75_BEST_H = 2929.0
# Lemma B numeric check
chk = 0.0
for d, b in ((0.08, 0.04), (0.2, 0.04), (0.04, 0.04), (0.2, 0.3)):
    a = math.hypot(d, b)
    for i in range(20001):
        th = math.pi * i / 20000; u, v = a * math.cos(th), b * math.sin(th); dist = abs(v) if abs(u) <= d else math.hypot(abs(u) - d, v); chk = max(chk, dist / b)
def cheb_tail(N, rho, M, d):
    tot = 0.0; K = N + 1200
    for j in range(0, K):
        tj = j * j * (j * j - 1) / 3.0 * rho ** (-j)
        if tj == 0 and j < 2: continue
        sk_in = sum(rho ** (-k) for k in range(0, N + 1)); sk_all = 1 / (1 - 1 / rho)
        tot += tj * (sk_all if j > N else sk_all - sk_in)
    return 2 * 4 * M * tot / d ** 2 * 2 / 1.0 / 2   # 2 (interp) x 4M x sum / d^2 ; (x2/2 keeps the factor explicit)
def cheb_N(d, eta, M):
    rho = (eta + math.hypot(d, eta)) / d
    for N in range(8, 4000, 2):
        if cheb_tail(N, rho, M, d) <= TAIL: return N, rho
    return None, rho
def four_N(eta, M):
    # trig interpolation on [0,2pi]^2 with N points/dim (|k| <= N/2): tail of d0^2
    for N in range(64, 20000, 16):
        K = N // 2; e = math.exp(-eta); s0 = 2 * e ** (K + 1) * ((K + 1) ** 2 * (1 + e) / (1 - e) ** 2) if False else 0.0
        # sum_{|k0|>K} k0^2 e^{-|k0| eta} * sum_{all k1} e^{-|k1| eta}  +  sum_{|k0|<=K} k0^2 e^{-|k0|eta} * sum_{|k1|>K} e^{-|k1| eta}
        A_all = (1 + e) / (1 - e); A_out = 2 * e ** (K + 1) / (1 - e)
        B_out = 2 * sum(k * k * e ** k for k in range(K + 1, K + 4000)); B_in = 2 * sum(k * k * e ** k for k in range(1, K + 1))
        if 2 * M * (B_out * A_all + B_in * A_out) <= TAIL: return N
    return None
# tube-cover feasibility per survey point
surv = []
for p in P:
    R95 = p['Mz']['0.95']['R']; M95 = p['Mz']['0.95']['M_R']
    surv.append(dict(name=p['name'], Rloc=p['Rloc_2D'], R95=R95, M95=M95, eta_max_s002=R95 - 0.02, eta_max_s001=R95 - 0.01))
scen = [dict(lab='interior (dm-like: R95 = 0.0864, M = 353)', eta=0.06, s=0.02, M=353.0),
        dict(lab='typical (eta = 0.05, M = 650)', eta=0.05, s=0.02, M=650.0),
        dict(lab='uniform worst (R95(pi,0) = 0.0454 with M_max = 927)', eta=0.035, s=0.01, M=927.0)]
rows = []
for sc in scen:
    for h in (0.04, 0.08, 0.16, 0.24, 0.40):
        d = h / 2; N, rho = cheb_N(d, sc['eta'], sc['M']); pts = (N + 1) ** 2
        ntile = math.ceil(AREA / h ** 2 + PER / h / 2 + 1); fft_h = ntile * (pts * SEC_PT + LPSI + LPSI_OFF) / 3600
        rows.append(dict(scenario=sc['lab'], eta=sc['eta'], s=sc['s'], M=sc['M'], h=h, d=d, rho=rho, N=N, points_per_tile=pts, tiles=ntile,
                         points_total=ntile * pts, density_per_unit_area=pts / h ** 2, sample_hours=fft_h, S_core_model=S_core(d)))
four = []
for sc in scen:
    N = four_N(sc['eta'], sc['M']); four.append(dict(scenario=sc['lab'], eta=sc['eta'], M=sc['M'], N_per_dim=N, points_torus=N * N, points_Delta_sym16=N * N / 16,
                                                     hours_Delta_sym16=N * N / 16 * SEC_PT / 3600))
eta_need = []
for eta in (0.06, 0.1, 0.2, 0.3, 0.5):
    N = four_N(eta, 927.0); eta_need.append(dict(eta=eta, N=N, hours_Delta_sym16=N * N / 16 * SEC_PT / 3600))
# tube-cover survey cost (real grid sup-spacing 2s), per point cost from the A75 survey wall
wall75 = dmap['wall_s'] / len(dmap['points'])
tube = [dict(s=s, points=math.ceil(AREA / (2 * s) ** 2 + PER / (2 * s) / 2 + 1), sec_per_point=wall75, hours=math.ceil(AREA / (2 * s) ** 2 + PER / (2 * s) / 2 + 1) * wall75 / 3600) for s in (0.01, 0.02)]
# corners: spacing from chord target with S ~ 1.53e-3 (A74 dm) ; costs from A76 logs
def resdur(n):
    f = os.path.join(HERE, 'logs', n + '.res')
    if not os.path.exists(f): return None
    L = open(f).read().split('\n'); import datetime as dt
    t0 = dt.datetime.fromisoformat(L[0].split()[1]); t1 = [l for l in L if l.startswith('exit=')]
    return (dt.datetime.fromisoformat(t1[0].split()[2]) - t0).total_seconds() if t1 else None
meas = {k: resdur(k) for k in ('texb76_I1', 'build76_I1', 'fiber76_I1_ew', 'admm76_I1_q4', 'admm76_I1_q0', 'texb76_V', 'build76_V', 'fiber76_V_ew', 'admm76_V_q4', 'admm76_V_q0')}
v = [x for x in meas.values() if x]
kb = sum(x for x in (meas['texb76_I1'], meas['build76_I1']) if x) or 160.0; fb = meas['fiber76_I1_ew'] or 170.0; ad = meas['admm76_I1_q4'] or 120.0
corner = []
for S in (1.531e-3, 3.0e-3):
    hs = math.sqrt(4 * CHORD_TGT / S); nc = math.ceil(AREA / hs ** 2 + PER / hs / 2 + 1)
    corner.append(dict(S=S, h_sub=hs, corners=nc, hours_full_resolve_7nodes=nc * (kb + fb + 7 * ad) / 3600, hours_reuse_witness=nc * (kb + fb) / 3600,
                       hours_reuse_2nodes=nc * (kb + 2 * fb + 2 * ad) / 3600))
out = dict(label='Lemma A (tube cover) + Lemma B (ellipse in tube): proved; Chebyshev/Fourier tail: standard theorem; sizing/budget: numeric model',
           U1='U(1)-false', lemmaB_check_max_dist_over_b=chk, survey_tube=surv, cheb_rows=rows, fourier_global=four, fourier_eta_scan_M927=eta_need, tube_cover=tube,
           corner_model=corner, measured_s=meas, A75_best_hours=A75_BEST_H,
           scaling_note='N ~ (d/eta) log(M/(eta^2 tail)) so points per unit area ~ (N/2d)^2 ~ (log/(2 eta))^2 is INDEPENDENT of the tile size: the strip removes d < R but not the sample density; only a larger eta (a sharper analyticity radius) or a smaller log factor cuts it.')
json.dump(out, open(os.path.join(HERE, 'a76_strip_bound.json'), 'w'), indent=1)
print('lemmaB max dist/b', chk)
for r in rows: print('CHEB', json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in r.items()}))
for r in four: print('FOUR', json.dumps(r))
for r in eta_need: print('ETA', json.dumps(r))
for r in tube: print('TUBE', json.dumps(r))
for r in corner: print('CORNER', json.dumps(r))
print('MEAS', json.dumps(meas))
