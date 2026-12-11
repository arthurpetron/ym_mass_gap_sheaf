"""A17 rigorous (arb, python-flint) constants for the cubic end kernel p (p_A17.json), g = k - p.
Machinery copied from rig_block.py / rig_epsl1.py (Addenda 5, 7, 8): radial reduction, class C'(kappa), b = 0 dual certificate
(w = a(theta), backward from a(pi) = 0, certified iff a(0) >= 0), with k_> replaced by g = k - p.
Also: eps_p = sup |g|/k, min p > 0, L_p = sup |d log p / d theta|, kappa1 (property of k).
usage: rig_p.py p.json NA N out.json job1 job2 ...   job = name:KM:gamma:mode, mode in {plus, minus, abs, sq}
   plus : gamma*k + g >= 0  (J/I >= -gamma)      minus: gamma*k - g >= 0 (J/I <= gamma)
   abs  : gamma*k - |g| >= 0 (eps_L1)            sq   : gamma*k - g^2/k >= 0 (gamma2* for Cauchy-Schwarz)"""
from flint import arb, ctx
import json, sys, math, time, resource
ctx.prec = 110
t0 = time.time()
w = arb(779)/1000; SM = 30
pc = [arb(t) for t in json.load(open(sys.argv[1]))['c']]; assert len(pc) == 4
coef = [(s+1)*w**(s*(s+2)) for s in range(SM+1)]
tailK = arb(0, (sum(arb((s+1)**6)*w**(s*(s+2)) for s in range(SM+1, SM+60))*4).upper())
PI = arb.pi()
def series(x, deriv):
    """returns K, g = K - P, K_x, K_xx, P, P_x (balls; series tail ball added to K-quantities)"""
    U0, U1 = x*0+1, 2*x; D0, D1 = x*0, x*0+2; E0, E1 = x*0, x*0
    K = coef[0]*U0 + coef[1]*U1; Kx = coef[1]*D1; Kxx = x*0
    P = pc[0]*U0 + pc[1]*U1; Px = pc[1]*D1
    for s in range(2, SM+1):
        U2 = 2*x*U1 - U0
        D2 = 2*U1 + 2*x*D1 - D0
        if deriv:
            E2 = 4*D1 + 2*x*E1 - E0; Kxx += coef[s]*E2; E0, E1 = E1, E2
        Kx += coef[s]*D2
        K += coef[s]*U2
        if s <= 3: P += pc[s]*U2; Px += pc[s]*D2
        U0, U1 = U1, U2; D0, D1 = D1, D2
    K = K + tailK
    return K, K - P, Kx + tailK, Kxx + tailK, P, Px
def cell(lo, hi):
    return (lo+hi)/2 + arb(0, ((hi-lo)/2).upper())
out = {'p_c': [str(c) for c in pc]}
NA = int(sys.argv[2]); kap1 = -1e9
for i in range(NA):
    th = cell(PI*i/NA, PI*(i+1)/NA); x = th.cos()
    K, g, Kx, Kxx, P, Px = series(x, True)
    assert K.lower() > 0
    r = Kx/K; sn2 = 1 - x*x
    rad = -x*r + sn2*(Kxx/K - r*r); tan = -x*r
    kap1 = max(kap1, float((-rad).upper()), float((-tan).upper()))
kap1u = math.ceil(kap1*1e5)/1e5
out['kappa1_upper_float_of_arb'] = kap1; out['kappa1_used'] = kap1u
print('kappa1 <=', kap1, 'using', kap1u, ' t=%.0fs' % (time.time()-t0), flush=True)
N = int(sys.argv[3]); h = PI/N
cells = []; eps = 0.0; pmin = math.inf; Lp = 0.0
for i in range(1, N+1):
    th = cell(PI*(i-1)/N, PI*i/N); x = th.cos()
    K, g, _, _, P, Px = series(x, False)
    sn = th.sin()
    eps = max(eps, float((abs(g)/K).upper()))
    pmin = min(pmin, float(P.lower()))
    if P.lower() > 0: Lp = max(Lp, float((abs(sn*Px)/P).upper()))
    else: Lp = math.inf
    cells.append((K, g, 1 - x*x))
out['eps_p_upper'] = eps; out['p_min_lower'] = pmin; out['L_p_upper'] = Lp
print('eps_p <=', eps, ' min p >=', pmin, ' L_p <=', Lp, ' t=%.0fs' % (time.time()-t0), flush=True)
def certify(Mfun, kap):
    a = arb(0); St = 1e-9
    for i in range(N, 0, -1):
        K, g, s2 = cells[i-1]
        M = Mfun(K, g, s2)
        P1 = -kap*PI*i/N; P2 = kap*(PI - PI*(i-1)/N)
        St = max(1e-9, St)
        for _try in range(80):
            A = a + arb(0, (h*arb(St)).upper())
            sup = max((-A*P1).upper(), (-A*P2).upper()) + (-M).upper()
            if abs(float(sup)) <= St: break
            St = 2*abs(float(sup))
        else:
            raise RuntimeError('no consistent slope at cell %d' % i)
        a = a - h*arb(sup)
        St = 1.5*abs(float(sup))
    return a
MF = {'plus': lambda G: (lambda K, g, s2: (G*K + g)*s2), 'minus': lambda G: (lambda K, g, s2: (G*K - g)*s2),
      'abs': lambda G: (lambda K, g, s2: (G*K - abs(g))*s2), 'sq': lambda G: (lambda K, g, s2: (G*K - g*g/K)*s2)}
out['jobs'] = []
for job in sys.argv[5:]:
    name, KM, G, mode = job.split(':')
    kap = arb(KM)*arb(str(kap1u)); a0 = certify(MF[mode](arb(G)), kap)
    rec = dict(name=name, KM=KM, gamma=G, mode=mode, a0_lower=float(a0.lower()), certified=bool(a0.lower() >= 0))
    out['jobs'].append(rec); print(json.dumps(rec), ' t=%.0fs' % (time.time()-t0), flush=True)
out['NA'] = NA; out['N'] = N; out['prec'] = ctx.prec; out['SM'] = SM
out['cpu_s'] = time.process_time(); out['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
json.dump(out, open(sys.argv[4], 'w'), indent=1)
