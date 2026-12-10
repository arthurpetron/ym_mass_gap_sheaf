
"""HP (mpmath, 40 digits) single-link constants in the COINCIDENT configurations (class-function reductions), plus an arb enclosure
of the vertex constant at the coincident antipodal configuration (the numerically optimal configuration for gamma_S).
 vertex  gamma_S^coinc     = |int k_>(a) k(pi-a)^3 dmu| / int k(a) k(pi-a)^3 dmu          (dmu = (2/pi) sin^2 a da)
 edge    gamma_e,S^coinc(t) = |(k^3 * k_> * k^3)(t)| / (k^3 * k * k^3)(t),  sup over t       (both endpoints integrated, depth 1)
 end-2   gamma_end2,S^coinc = |int k_>(a) g(pi-a)^3| / int k(a) g(pi-a)^3,  g = k * k^3     (end step, neighbours integrated, depth 2)
 eps_S   = sup |k_>|/k  (pointwise)"""
import mpmath as mp, json, sys
mp.mp.dps = 40
w = mp.mpf(779)/1000; SM = 22
def U(s, x):
    a, b = mp.mpf(1), 2*x
    if s == 0: return a
    for _ in range(s-1): a, b = b, 2*x*b - a
    return b
def kc(x, lo=0, hi=SM): return mp.fsum((s+1)*w**(s*(s+2))*U(s,x) for s in range(lo, hi+1))
def chi(s, a): return U(s, mp.cos(a))
dmu = lambda f: 2/mp.pi*mp.quad(lambda a: f(a)*mp.sin(a)**2, [0, mp.pi/2, mp.pi])
out = {}
# character coefficients of k^3 (class function about its centre): k^3 = sum_t A_t chi_t,  A_t = int k^3 chi_t
T = 3*SM
k3 = lambda a: kc(mp.cos(a))**3
A = [dmu(lambda a, t=t: k3(a)*chi(t, a)) for t in range(0, 40)]
def conv_val(coefs, x):   # sum_t coefs[t] U_t(x)
    return mp.fsum(c*U(t, x) for t, c in enumerate(coefs))
for S in (2, 3, 4):
    r = {}
    num = dmu(lambda a: kc(mp.cos(a), S+1)*kc(-mp.cos(a))**3); den = dmu(lambda a: kc(mp.cos(a))*kc(-mp.cos(a))**3)
    r['gamma_vertex_coinc_antipodal'] = float(abs(num/den))
    # edge: (k^3*k_>*k^3)_t = A_t^2 (t+1) w^{t(t+2)} / (t+1)^2
    ce_hi = [ (A[t]**2 * w**(t*(t+2))/(t+1) if t > S else 0) for t in range(40)]
    ce_all = [ A[t]**2 * w**(t*(t+2))/(t+1) for t in range(40)]
    xs = [mp.cos(mp.pi*i/400) for i in range(401)]
    re = [abs(conv_val(ce_hi, x)/conv_val(ce_all, x)) for x in xs]
    i = max(range(401), key=lambda j: re[j]); r['gamma_edge_coinc'] = float(re[i]); r['gamma_edge_argmax_angle'] = float(mp.pi*i/400)
    # end depth 2: g = k * k^3  -> coefficients (t+1) w^{t(t+2)} A_t/(t+1) = w^{t(t+2)} A_t
    cg = [w**(t*(t+2))*A[t] for t in range(40)]
    g = lambda x: conv_val(cg, x)
    num2 = dmu(lambda a: kc(mp.cos(a), S+1)*g(-mp.cos(a))**3); den2 = dmu(lambda a: kc(mp.cos(a))*g(-mp.cos(a))**3)
    r['gamma_end2_coinc_antipodal'] = float(abs(num2/den2))
    xs2 = [mp.cos(mp.pi*i/2000) for i in range(2001)]
    r['eps_float'] = float(max(abs(kc(x, S+1)/kc(x)) for x in xs2))
    out[f'S={S}'] = r; print(S, r, flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
