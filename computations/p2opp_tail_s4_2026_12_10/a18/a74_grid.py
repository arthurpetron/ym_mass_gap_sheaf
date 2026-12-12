"""A74 Goal 2: grid choice for the dm-centred 2D Cauchy-FFT (d = 0.02, h = 0.04 macro-square), numeric design model (A72 model, A71 coefficients/candidates).
Also the asymmetric-grid reduction: with r0 = r1 and W_X proved (A73), S1 = sup||d1^2|| uses Zhat_ba; coefficients with b >= N1 do not exist, so
S1(N0 x N1) >= S(Nmin x Nmin) up to alias (kappa uses the actual grid). Hence an asymmetric grid is dominated by the symmetric Nmin grid (fewer points)."""
import json, os, math
HERE = os.path.dirname(os.path.abspath(__file__)); c = json.load(open(os.path.join(HERE, 'a71_cauchy2d_pc.json'))); a72 = json.load(open(os.path.join(HERE, 'a72_reach.json')))
K, rho = a72['design']['model_K'], a72['design']['model_rho']; WN2 = 4.111428885058031
def model(d, r, N0, N1, R, MR, Nt0=None, Nt1=None):
    Nt0 = Nt0 or N0; Nt1 = Nt1 or N1
    kap = 1 / ((1 - (r / R) ** N0) * (1 - (r / R) ** N1)) - 1; x = d / R; ex = al = tl = 0.0
    for a in range(2, Nt0):
        for b in range(Nt1):
            w = a * (a - 1) * d ** (a - 2 + b); ex += w * (K * rho ** (a + b) + (1e-15 * WN2 / r ** (a + b) if a + b > 4 else 0.0)); al += w * MR * R ** -(a + b) * kap
    for a in range(2, 500):
        for b in range(500):
            if a >= Nt0 or b >= Nt1: tl += a * (a - 1) * x ** (a - 2 + b)
    tl *= MR / R ** 2; return dict(S=ex + al + tl, exact_frob=ex, alias=al, tail=tl)
res = {}
for (N0, N1) in [(15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (19, 15), (19, 17)]:
    J = [(j, k) for j in range(N0) for k in range(N1)]; pts = sum(1 for (j, k) in J if (j, k) <= ((-j) % N0, (-k) % N1))
    for r in (0.02, 0.0205, 0.021):
        for cd in c['candidates']:
            if cd['f'] < 0.8: continue
            S0 = model(0.02, r, N0, N1, cd['R'], cd['M_R']); S1 = model(0.02, r, N0, N1, cd['R'], cd['M_R'], min(N0, N1), min(N0, N1))
            key = f'{N0}x{N1} r={r} f={cd["f"]}'; res[key] = dict(points=pts, S0=S0, S1=S1, S=max(S0['S'], S1['S']))
for k, v in res.items(): print(k, 'pts', v['points'], 'S=%.3e' % v['S'], 'S0 tail %.2e alias %.2e' % (v['S0']['tail'], v['S0']['alias']), 'S1 tail %.2e' % v['S1']['tail'])
json.dump(dict(label='numeric (design model)', U1='U(1)-false', d=0.02, target_S=2.58e-3, note='A71 (p_c=pi/4+0.01) R/M_R candidates used as proxy for dm; the production run recomputes R_loc_2D(dm), M_R exactly', res=res), open(os.path.join(HERE, 'a74_grid.json'), 'w'), indent=1)