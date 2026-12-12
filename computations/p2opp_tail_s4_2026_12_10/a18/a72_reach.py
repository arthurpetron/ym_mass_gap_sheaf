"""A72 Goal 1: zero-cost reach scaling of the A71 2D polydisc Cauchy-FFT at p_c (pure arithmetic on a71_cauchy2d_pc.json; rigorous* (float), U(1)-false).
Same A71 bound, generalised to a box |x0| <= d0, |x1| <= d1 around p_c:
 sup ||d0^2 G'_poly|| <= sum_{2<=a<N0, b<N1} a(a-1) d0^(a-2) d1^b [E_ab/(r0^a r1^b) + M_R R^-(a+b) kappa] + M_R/R^2 sum_{a>=N0 or b>=N1, a>=2} a(a-1) x0^(a-2) x1^b,  x_i = d_i/R,
 best R over the A71 candidate radii (M_R stored per candidate).  sup ||d1^2|| on a box = sup ||d0^2|| on the swapped box (W_X: Zhat_ab <-> Zhat_ba, A70/A71).
Square of side h with all corners certified, contained in the box: chord_2D = (h^2/8)(S0 + S1) (bilinear-interpolation lemma, A70).
Also a design model for future FFTs (Taylor-coefficient model fitted to the A71 coefficients; numeric, design only)."""
import json, os, math
HERE = os.path.dirname(os.path.abspath(__file__)); c = json.load(open(os.path.join(HERE, 'a71_cauchy2d_pc.json')))
N0, N1, r0, r1 = c['N0'], c['N1'], c['r0'], c['r1']; WN2 = 4.111428885058031; fro = c['fro']
coefL = {tuple(int(x) for x in k.strip('()').split(',')): v for k, v in c['coefL'].items()}
def E(a, b, sw=False):
    if sw: a, b = b, a                       # W_X: d1^2 on the box = d0^2 on the swapped box; coefficient (a,b) <-> (b,a)
    if (a, b) in coefL: return coefL[(a, b)]['sup_psi'] + coefL[(a, b)]['herm_term'], True
    return WN2 * fro[a][b], False
def bound(d0, d1, R, MR, rr0=r0, rr1=r1, n0=N0, n1=N1):
    k0, k1 = rr0 / R, rr1 / R; kap = 1 / ((1 - k0 ** n0) * (1 - k1 ** n1)) - 1; x0, x1 = d0 / R, d1 / R; ex = fr = al = tl = 0.0
    for a in range(2, n0):
        for b in range(n1):
            w = a * (a - 1) * d0 ** (a - 2) * d1 ** b; e, isx = E(a, b); t = w * e / (rr0 ** a * rr1 ** b)
            if isx: ex += t
            else: fr += t
            al += w * MR * R ** -(a + b) * kap
    for a in range(2, 600):
        for b in range(0, 600):
            if a >= n0 or b >= n1: tl += a * (a - 1) * x0 ** (a - 2) * x1 ** b
    tl *= MR / R ** 2
    return dict(total=ex + fr + al + tl, exact=ex, frob=fr, alias=al, tail=tl)
def best(d0, d1):
    rs = [bound(d0, d1, cd['R'], cd['M_R']) | dict(R=cd['R'], f=cd['f']) for cd in c['candidates']]
    return min(rs, key=lambda x: x['total'])
out = dict(label='rigorous* (float)', U1='U(1)-false', source='a71_cauchy2d_pc.json', p_c=c['p_c'], N0=N0, N1=N1, r=r0, Rloc_2D_pc=c['Rloc_2D_pc'], sym={}, box={}, squares={})
print('symmetric polydiscs |x0|,|x1| <= d about p_c:  S(d) [= S0 = S1 by W_X],  chord_2D(h=2d) = (h^2/4) S')
for d in (0.01, 0.0125, 0.015, 0.0175, 0.02, 0.025, 0.03):
    b = best(d, d); ch = (2 * d) ** 2 / 4 * b['total']; out['sym'][str(d)] = b | dict(h=2 * d, chord_2D=ch)
    print(f"d={d:<7} f={b['f']} S={b['total']:.4e} (exact {b['exact']:.3e} frob {b['frob']:.3e} alias {b['alias']:.3e} tail {b['tail']:.3e}) chord(h={2*d:.3f})={ch:.3e}")
# asymmetric box for Q_1 = [pi/4+0.02, pi/4+0.04] x [pi/4, pi/4+0.02]: x0 in [0.01, 0.03], x1 in [-0.01, 0.01] -> |x0|<=0.03, |x1|<=0.01
S0 = best(0.03, 0.01); S1 = best(0.01, 0.03)            # S1 = sup ||d1^2|| = sup ||d0^2|| on the swapped box
ch = (0.02 ** 2 / 8) * (S0['total'] + S1['total']); out['box']['Q1'] = dict(d0=0.03, d1=0.01, S0=S0, S1=S1, chord_2D=ch)
print(f"Q1 box |x0|<=0.03,|x1|<=0.01: S0={S0['total']:.4e} (tail {S0['tail']:.2e}) S1={S1['total']:.4e} (tail {S1['tail']:.2e}) chord(h=0.02)={ch:.3e}")
# off-centre squares with one corner at p1 = (pi/4, pi/4): [pi/4, pi/4+h]^2, box |x| <= h - 0.01
for h in (0.025, 0.03, 0.035, 0.04):
    d = h - 0.01; b = best(d, d); ch = h * h / 4 * b['total']; out['squares'][f'[pi/4,pi/4+{h}]^2'] = b | dict(h=h, d=d, chord_2D=ch)
    print(f"square [pi/4,pi/4+{h}]^2 (|x|<={d:.3f}): S={b['total']:.4e} tail {b['tail']:.2e} chord={ch:.3e}")
# design model for future FFTs (numeric): |Taylor coeff| model C_ab <= K rho^(a+b) fitted to A71 L_psi coefficients; floor = 1e-15 x WN2 / r^(a+b)
ls = [(a + b, math.log(E(a, b)[0] / (r0 ** a * r1 ** b))) for (a, b) in coefL]
nb_ = len(ls); sx = sum(x for x, _ in ls); sy = sum(y for _, y in ls); sxx = sum(x * x for x, _ in ls); sxy = sum(x * y for x, y in ls)
sl_ = (nb_ * sxy - sx * sy) / (nb_ * sxx - sx * sx); ic = (sy - sl_ * sx) / nb_; K, rho = math.exp(ic), math.exp(sl_)
MRs = {cd['f']: (cd['R'], cd['M_R']) for cd in c['candidates']}
def model(d, r, N, R, MR):
    kap = 1 / (1 - (r / R) ** N) ** 2 - 1; x = d / R; ex = al = tl = 0.0
    for a in range(2, N):
        for b in range(N):
            w = a * (a - 1) * d ** (a - 2 + b); ex += w * (K * rho ** (a + b) + 1e-15 * WN2 / r ** (a + b) if a + b > 4 else K * rho ** (a + b)); al += w * MR * R ** -(a + b) * kap
    for a in range(2, 400):
        for b in range(400):
            if a >= N or b >= N: tl += a * (a - 1) * x ** (a - 2 + b)
    return ex + al + tl * MR / R ** 2
des = {}
print(f'design model K={K:.3e} rho={rho:.3e} (Taylor coeff of L_psi G_poly per order)')
for h in (0.04, 0.05, 0.06):
    d = h / 2; bestd = None
    for f, (R, MR) in MRs.items():
        for r in [x / 1000 for x in range(8, 61, 2)]:
            if r >= R: continue
            for N in range(8, 33):
                S = model(d, r, N, R, MR); pts = N * N // 2 + 2
                if S < 2.5e-3 and (bestd is None or pts < bestd['points'] or (pts == bestd['points'] and S < bestd['S'])): bestd = dict(f=f, R=R, r=r, N0=N, N1=N, S=S, points=pts, chord=h * h / 4 * S)
    des[str(h)] = bestd; print(f'macro h={h} d={d}:', json.dumps(bestd))
out['design'] = dict(model_K=K, model_rho=rho, target='S < 2.5e-3 (centered square, side h)', best=des, note='numeric design model only (A71 coefficients extrapolated); FFT must be re-run at the new centre')
json.dump(out, open(os.path.join(HERE, 'a72_reach.json'), 'w'), indent=1)
