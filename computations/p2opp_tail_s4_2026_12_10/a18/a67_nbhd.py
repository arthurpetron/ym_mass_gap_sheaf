"""A67: certified interior neighbourhoods of p1 = (pi/4,pi/4) and p4 = (pi/2,pi/2) from a66_cauchy_<p>.json (same arithmetic as a66_nbhd.py, which wrote
a66_nbhd.json; this script writes a67_nbhd.json and adds local-disk sups S_k(delta), k = 1..4, delta in {0, 0.01, 0.02, 0.03, 0.04, 0.08}).
S_k(d) = certified sup_{|z|<=d (complex), psi} ||d^k_0 G'_poly(t* + z e0, psi)||_op (A49 Cauchy-FFT theorem); same for d_1 on the e1-line by t0<->t1 (A56 W_X).
Neighbourhoods: lambda_min(G'_smooth(t,psi) + L_{t*}(psi)) >= m_fib(t*) - 2 eta_2D - ||f(t) - f(t*)|| (A64 eta_2D; fiber minima A60 p1 3.122e-7, A65 p4 9.43e-8).
rigorous* (float), U(1)-false."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); J = lambda f: json.load(open(os.path.join(HERE, f)))
eta2 = J('a64_eta2d.json')['two_eta_2D']; MFIB = dict(p1=3.122e-7, p4=9.43e-8)
def mk(c):
    N, NL, r, R, MR = c['N'], c['NL'], c['r'], c['R'], c['M_R']; rho = r / R; WN2 = 4.111428885058031
    E = lambda n: (c['coefL'][str(n)]['sup_psi'] + c['coefL'][str(n)]['herm_term']) if n < NL else WN2 * c['fro'][n]
    al = lambda n: MR / R ** n * rho ** N / (1 - rho ** N)
    ff = lambda n, k: math.prod(range(n - k + 1, n + 1))      # falling factorial n^(k) (A66 used factorial quotients: same value, slower)
    def S(k, d):
        s = sum(ff(n, k) * (d ** (n - k) if n > k else 1.0) * (E(n) / r ** n + al(n)) for n in range(k, N))
        return s + (sum(ff(n, k) * (d / R) ** (n - k) * MR / R ** k for n in range(N, 4000)) if d > 0 else 0.0)
    return S
def bis(f, lo=0.0, hi=0.05):
    for _ in range(100):
        m = 0.5 * (lo + hi); lo, hi = (m, hi) if f(m) else (lo, m)
    return lo
out = dict(tag='U(1)-false', label='rigorous* (float)', two_eta_2D=eta2, fiber_min=MFIB, points={})
for p in [q for q in ('p1', 'p4') if os.path.exists(os.path.join(HERE, f'a66_cauchy_{q}.json'))]:
    c = J(f'a66_cauchy_{p}.json'); S = mk(c); spare = MFIB[p] - eta2; M2D = c['MZ_2D']['M_R']; R2 = c['R2']
    mix = lambda d: M2D / (R2 - d) ** 2
    d_axis = bis(lambda d: d * S(1, d) < spare)
    d_linf = bis(lambda d: 2 * d * S(1, d) + d * d * mix(d) < spare)
    d_l1 = bis(lambda d: d * S(1, d) + d * d / 4 * mix(d) < spare)
    sups = {str(d): {f'S{k}': S(k, d) for k in (1, 2, 3, 4)} for d in (0.0, 0.01, 0.02, 0.03, 0.04, 0.08)}
    rec = dict(spare=spare, sups=sups, M_R2D=M2D, R2=R2, R=c['R'], r=c['r'], mix_at_dlinf=mix(d_linf), delta_axis_1D=d_axis, delta_linf_2D=d_linf, delta_l1_2D=d_l1,
               sanity=c['sanity'], Rloc_e0=c['Rloc_e0'], Rloc_2D_linf=c['Rloc_2D_linf'], g00=c.get('g00'), l0=c.get('l0'), l1=c.get('l1'))
    out['points'][p] = rec
    print(p, json.dumps({k: v for k, v in rec.items() if k != 'sanity'}))
    for s in c['sanity']: print('  sanity', json.dumps(s))
json.dump(out, open(os.path.join(HERE, 'a67_nbhd.json'), 'w'), indent=1)
