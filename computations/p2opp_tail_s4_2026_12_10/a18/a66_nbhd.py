"""A66 Goal 2: certified 2D open neighbourhoods of p1 = (pi/4,pi/4) and p4 = (pi/2,pi/2) and Delta tiling sizing, pure arithmetic on a66_cauchy_<p>.json.
f(t, psi) = G'_poly(t, psi).  S_k(d) = certified sup_{|z|<=d, psi} ||d^k_0 f(t* + z e0, psi)||_op (A49 theorem; a66_cauchy1d.py); by the t0<->t1 symmetry (A56 W_X, signed
permutation; t* on the diagonal) the same bound holds for d^k_1 f on the e1-line through t*.  Mixed derivative on the box |s_i| <= d: 2-variable Cauchy on the l_inf polydisc
of radius R2 about t* (M_R^2D crude, A49 sec.1(d) with A63 D(R)): ||d0 d1 f(t)|| <= M_R^2D / (R2 - d)^2.
Path t* -> t* + s1 e1 -> t* + s: ||f(t*+s) - f(t*)|| <= |s1| S_1(|s1|) + |s0| (S_1(|s0|) + |s1| M_R^2D/(R2-d)^2).
Transfer: lambda_min(G'_smooth(t) + L_{t*}(psi)) >= m_fib(t*) - 2 eta_2D - ||f(t) - f(t*)||  (A64 eta_2D; fiber minima A60/A65).  rigorous* (float), U(1)-false.
Tiling (stand-in): bilinear cell error (h^2/4) M2, tensor cubic (h^4/192) M4, M_k = line sups (not box sups) -> numeric/conjectural."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
eta2 = J('a64_eta2d.json')['two_eta_2D']; MFIB = dict(p1=3.122e-7, p4=9.43e-8)
def mk(c):
    N, NL, r, R, MR = c['N'], c['NL'], c['r'], c['R'], c['M_R']; rho = r / R; WN2 = 4.111428885058031
    E = lambda n: (c['coefL'][str(n)]['sup_psi'] + c['coefL'][str(n)]['herm_term']) if n < NL else WN2 * c['fro'][n]
    al = lambda n: MR / R ** n * rho ** N / (1 - rho ** N)
    ff = lambda n, k: math.factorial(n) // math.factorial(n - k)
    def S(k, d):
        s = sum(ff(n, k) * (d ** (n - k) if n > k else 1.0) * (E(n) / r ** n + al(n)) for n in range(k, N))
        return s + (sum(ff(n, k) * (d / R) ** (n - k) * MR / R ** k for n in range(N, 4000)) if d > 0 else 0.0)
    return S
def bis(f, lo=0.0, hi=0.05):
    for _ in range(100):
        m = 0.5 * (lo + hi); lo, hi = (m, hi) if f(m) else (lo, m)
    return lo
out = dict(tag='U(1)-false', two_eta_2D=eta2, fiber_min=MFIB, points={})
for p in [q for q in ('p1', 'p4') if os.path.exists(os.path.join(HERE, f'a66_cauchy_{q}.json'))]:
    c = J(f'a66_cauchy_{p}.json'); S = mk(c); spare = MFIB[p] - eta2; M2D = c['MZ_2D']['M_R']; R2 = c['R2']
    mix = lambda d: M2D / (R2 - d) ** 2
    d_axis = bis(lambda d: d * S(1, d) < spare)
    d_linf = bis(lambda d: 2 * d * S(1, d) + d * d * mix(d) < spare)
    d_l1 = bis(lambda d: d * S(1, d) + d * d / 4 * mix(d) < spare)
    # first-order only (if the mixed term were the line value): diagnostic
    d_lin = spare / (2 * S(1, 0.0))
    rec = dict(spare=spare, S1_center=S(1, 0.0), S2_center=S(2, 0.0), S3_center=S(3, 0.0), S4_center=S(4, 0.0),
               S1_d=S(1, d_linf), M_R2D=M2D, R2=R2, mix_at_dlinf=mix(d_linf), delta_axis_1D=d_axis, delta_linf_2D=d_linf, delta_l1_2D=d_l1,
               delta_linf_firstorder_only_diag=d_lin, sanity=c['sanity'], Rloc_e0=c['Rloc_e0'], Rloc_2D_linf=c['Rloc_2D_linf'])
    tl = []
    for dcell in (0.01, 0.03):
        M2 = S(2, dcell); M4 = S(4, dcell)
        for sp in (9.43e-8, 3.122e-7, 1.0e-6):
            hb = math.sqrt(4 * sp / M2); hc = (192 * sp / M4) ** 0.25
            tl.append(dict(line_sup_radius=dcell, M2=M2, M4=M4, spare=sp, h_bilinear=hb, cells_bilinear=(math.pi ** 2 / 4) / hb ** 2, h_cubic=hc, cells_cubic=(math.pi ** 2 / 4) / hc ** 2))
    rec['tiling'] = tl; out['points'][p] = rec
    print(p, json.dumps({k: v for k, v in rec.items() if k not in ('tiling', 'sanity')}))
    for t in tl: print('  tile', json.dumps(t))
json.dump(out, open(os.path.join(HERE, 'a66_nbhd.json'), 'w'), indent=1)
