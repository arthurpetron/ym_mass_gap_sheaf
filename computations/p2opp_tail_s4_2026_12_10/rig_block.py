# Block constants via the convolution class (Lemma K, Addendum 7): rig_gamma4.py machinery with general S and kappa = KM*kappa1 (b = 0 both signs)

"""Rigorous (arb, python-flint) certificates for the vertex-cancellation constants at S=4 via the radial-profile reduction.
(A) kappa1 >= max_{theta in [0,pi]} max( -(log k)''(theta), -(log k)'(theta) cot theta )  [= -min Hess eigenvalue of log k on S^3]
(B) gamma4 sign +:  certificate w=a(theta) (affine, piecewise linear a) for  gam*I + J >= 0 over class C'(kappa), kappa=3*kappa1
(C) gamma4 sign -:  certificate w=a(theta)+b(theta)p  for gam*I - J >= 0
(D) gamma2 Cauchy-Schwarz:  certificate w=a(theta) for gam2*I - int (k_>^2/k) Phi sin^2 >= 0
All with k = sum (s+1) w^{s(s+2)} U_s(cos theta), w=0.779, truncated at s=30 plus tail ball."""
from flint import arb, ctx
import json, sys, math, time, resource
ctx.prec = 110
t0 = time.time()
w = arb(779)/1000; SM = 30; S = int(sys.argv[7]); KM = sys.argv[8]   # truncation S, kappa multiplier (kappa = KM*kappa1)
coef = [(s+1)*w**(s*(s+2)) for s in range(SM+1)]
tailK = arb(0, (sum(arb((s+1)**6)*w**(s*(s+2)) for s in range(SM+1, SM+60))*4).upper())
PI = arb.pi()
def series(x, deriv):
    """returns K, K_>, K_x, K_xx  (as balls, tails added)"""
    U0, U1 = x*0+1, 2*x; D0, D1 = x*0, x*0+2; E0, E1 = x*0, x*0
    K = coef[0]*U0 + coef[1]*U1; Kg = x*0
    Kx = coef[1]*D1; Kxx = x*0
    for s in range(2, SM+1):
        U2 = 2*x*U1 - U0
        if deriv:
            D2 = 2*U1 + 2*x*D1 - D0; E2 = 4*D1 + 2*x*E1 - E0
            Kx += coef[s]*D2; Kxx += coef[s]*E2; D0, D1, E0, E1 = D1, D2, E1, E2
        K += coef[s]*U2
        if s > S: Kg += coef[s]*U2
        U0, U1 = U1, U2
    return K+tailK, Kg+tailK, Kx+tailK, Kxx+tailK
def cell(lo, hi):
    return (lo+hi)/2 + arb(0, ((hi-lo)/2).upper())
out = {}
# ---------------- (A) kappa1 ----------------
NA = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
kap1 = -1e9
for i in range(NA):
    th = cell(PI*i/NA, PI*(i+1)/NA); x = th.cos()
    K, Kg, Kx, Kxx = series(x, True)
    assert K.lower() > 0
    r = Kx/K; sn2 = 1 - x*x
    rad = -x*r + sn2*(Kxx/K - r*r); tan = -x*r
    kap1 = max(kap1, float((-rad).upper()), float((-tan).upper()))
kap1u = math.ceil(kap1*1e5)/1e5
out['kappa1_upper_float_of_arb'] = kap1; out['kappa1_used'] = kap1u
kap = arb(KM)*arb(str(kap1u))
print('(A) kappa1 <=', kap1, ' using kappa1u =', kap1u, ' kappa =', float(KM)*kap1u, ' t=%.0fs' % (time.time()-t0), flush=True)
# ---------------- shared per-cell data ----------------
N = int(sys.argv[2]) if len(sys.argv) > 2 else 32768
h = PI/N
cells = []
for i in range(1, N+1):
    th = cell(PI*(i-1)/N, PI*i/N); x = th.cos()
    K, Kg, _, _ = series(x, False)
    cells.append((th, K, Kg, 1 - x*x))
print('cells done t=%.0fs' % (time.time()-t0), flush=True)
def certify(Mfun, bfun=None):
    """backward from a(pi)=0; returns a(0) ball (certificate valid iff a(0) >= 0 rigorously). a' = s_i exact on each cell;
    the enclosure of a on the cell is a_i + [-h St, h St] and we check |s_i| <= St (so the enclosure was valid)."""
    a = arb(0); St = 1e-9
    for i in range(N, 0, -1):
        th, K, Kg, s2 = cells[i-1]
        M = Mfun(K, Kg, s2)
        P1 = -kap*PI*i/N; P2 = kap*(PI - PI*(i-1)/N)    # superset of p-range on the cell
        St = max(1e-9, St)
        for _try in range(80):
            A = a + arb(0, (h*arb(St)).upper())
            if bfun is None:
                sup = max((-A*P1).upper(), (-A*P2).upper()) + (-M).upper()
            else:
                bL, bR = bfun(i-1), bfun(i)
                bb = cell(min(bL, bR), max(bL, bR)) if bL != bR else bL
                bp = (bR - bL)/h
                L = A + bp; C = M - kap*bb
                if min(bL, bR) > 0:
                    cand = [(bb*P1*P1 + L*P1 + C).lower(), (bb*P2*P2 + L*P2 + C).lower()]
                    v = -L/(2*bb)
                    if not (v.lower() > P2 or v.upper() < P1):
                        cand.append((C - L*L/(4*bb)).lower())
                else:
                    cand = [(L*P1 + C).lower(), (L*P2 + C).lower()]
                sup = -min(cand)
            if abs(float(sup)) <= St: break
            St = 2*abs(float(sup))
        else:
            raise RuntimeError('no consistent slope at cell %d' % i)
        s = arb(sup)
        a = a - h*s
        St = 1.5*abs(float(sup))
    return a
# (C) b knots from argv (exact decimals) at theta = j*pi/16; argv[9] for sign +, argv[10] for sign -
def mk(lst):
    ks = [arb(t) for t in lst.split(',')]; assert len(ks) == 17; return ks
bkP = mk(sys.argv[9]); bkM = mk(sys.argv[10])
assert N % 16 == 0
def mkb(bk):
    def bfun(j):   # b at theta_j = j*pi/N, piecewise linear between knots (exact rational interpolation)
        m = N//16; q, r = divmod(j, m)
        if q == 16: return bk[16]
        return bk[q] + (bk[q+1]-bk[q])*arb(r)/m
    return bfun
g_plus = arb(sys.argv[3]) if len(sys.argv) > 3 else arb('0.00345')
a0 = certify(lambda K, Kg, s2: (g_plus*K + Kg)*s2, mkb(bkP))
out['gamma4_plus'] = {'gamma': str(g_plus), 'a0_lower': float(a0.lower()), 'certified': bool(a0.lower() >= 0), 'b_knots': [str(b) for b in bkP]}
print('(B) sign + gamma', g_plus, 'a(0) in', a0.str(5), ' certified', a0.lower() >= 0, ' t=%.0fs' % (time.time()-t0), flush=True)
g_minus = arb(sys.argv[4]) if len(sys.argv) > 4 else arb('0.0034')
a0m = certify(lambda K, Kg, s2: (g_minus*K - Kg)*s2, mkb(bkM))
out['gamma4_minus'] = {'gamma': str(g_minus), 'a0_lower': float(a0m.lower()), 'certified': bool(a0m.lower() >= 0), 'b_knots': [str(b) for b in bkM]}
print('(C) sign - gamma', g_minus, 'a(0) in', a0m.str(5), ' certified', a0m.lower() >= 0, ' t=%.0fs' % (time.time()-t0), flush=True)
g2 = arb(sys.argv[5]) if len(sys.argv) > 5 else arb('0.0029')
a02 = certify(lambda K, Kg, s2: (g2*K - Kg*Kg/K)*s2)
out['gamma2_CS'] = {'gamma2': str(g2), 'a0_lower': float(a02.lower()), 'certified': bool(a02.lower() >= 0)}
print('(D) gamma2 CS bound', g2, 'a(0) in', a02.str(5), ' certified', a02.lower() >= 0, ' t=%.0fs' % (time.time()-t0), flush=True)
out['S'] = S; out['KM'] = KM; out['NA'] = NA; out['N'] = N; out['prec'] = ctx.prec; out['SM'] = SM
out['cpu_s'] = time.process_time(); out['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
json.dump(out, open(sys.argv[6] if len(sys.argv) > 6 else 'rig_block.json', 'w'), indent=1)
print(json.dumps(out, indent=1))
