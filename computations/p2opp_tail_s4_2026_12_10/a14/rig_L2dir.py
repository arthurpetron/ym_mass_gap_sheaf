"""A14 (MODE=twist when argv[8] == 'twist'): Lemma T directional constant  sup E[|l_k(d(c,u))| |<n,X>|]  over Psi in C'(2.5 kappa1) with 3 factors (G0 = 3L), weight k (full), first moment.
A14: rigorous (arb, python-flint) upper bound on the averaged transport constant of Lemma P' at S = 4 (directional L^2 constant).
Claim certified: for every conditional density of u = u_0^1 of the form  k_4(theta(u)) * Psi(u),  Psi = k_4(d(u,c1)) k(d(u,c2)) k(d(u,c3)),
and every unit direction X,   E[ l4(theta)^2 <n,X>^2 ] <= LAM,   l4 = d/dtheta log k_4.
Route (Addendum 14, Lemma D):  E[...] = int l4^2 beta_Psi(theta) k_4 Phi sin^2 / int k_4 Phi sin^2,  beta_Psi(theta) = E[n_x^2 | theta] <= beta*(kappa'(theta), G(theta)),
  kappa'(theta) = sin^2 kappa_tot + sin|cos| G0,  G(theta) = sin G0,  G0 = L4 + 2L,  kappa_tot = kappa4 + 2 kappa1;
  beta*(kp, G) = int_0^{pi/2} cos^2 s sin s e^{-lb(s)} ds / int sin s e^{-lb(s)} ds,  lb(s) = int_0^s min(kp sigma, G) dsigma;
then Phi in C'(kappa_tot) (A5 Step 2) and the A5 Step 3 dual certificate with M = (LAM - l4^2 beta*) k_4 sin^2, w = a + b p.
Usage: rig_L2dir.py N NC NS L2_list bknots.json out.json L2_list_also_b0"""
from flint import arb, ctx
import json, sys, math, time, resource
ctx.prec = 110; t0 = time.time()
w = arb(779) / 1000; SM = 30; PI = arb.pi()
coef = [(s + 1) * w ** (s * (s + 2)) for s in range(SM + 1)]
tailK = arb(0, (sum(arb((s + 1) ** 6) * w ** (s * (s + 2)) for s in range(SM + 1, SM + 60)) * 4).upper())
def series(x, S):
    """K, K_x, K_xx of k_S (S < 30: exact finite sum; S = 30: full kernel with tail ball on each)."""
    U0, U1 = x * 0 + 1, 2 * x; D0, D1 = x * 0, x * 0 + 2; E0, E1 = x * 0, x * 0
    K = coef[0] * U0 + coef[1] * U1; Kx = coef[1] * D1; Kxx = x * 0
    for s in range(2, S + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0; E2 = 4 * D1 + 2 * x * E1 - E0
        K += coef[s] * U2; Kx += coef[s] * D2; Kxx += coef[s] * E2; U0, U1, D0, D1, E0, E1 = U1, U2, D1, D2, E1, E2
    if S >= SM: K += tailK; Kx += tailK; Kxx += tailK
    return K, Kx, Kxx
def cell(lo, hi): return (lo + hi) / 2 + arb(0, ((hi - lo) / 2).upper())
out = {}
# ---- (A) kappa_S (A5 Step 2 formula) and L_S for S = 4 and full ----
NA = int(__import__('os').environ.get('NA', '200000'))
for S, nm in ((4, 'k4'), (SM, 'k')):
    kap = -1e9; L = 0.0; kmin = 1e9
    for i in range(NA):
        th = cell(PI * i / NA, PI * (i + 1) / NA); x = th.cos(); K, Kx, Kxx = series(x, S)
        assert K.lower() > 0
        r = Kx / K; sn2 = 1 - x * x
        rad = -x * r + sn2 * (Kxx / K - r * r); tan = -x * r
        kap = max(kap, float((-rad).upper()), float((-tan).upper())); L = max(L, float(abs(th.sin() * r).upper())); kmin = min(kmin, float(K.lower()))
    out[nm] = dict(kappa_upper=kap, L_upper=L, kmin_lower=kmin)
    print('(A)', nm, out[nm], 't=%.0fs' % (time.time() - t0), flush=True)
up = lambda v, d=5: math.ceil(v * 10 ** d) / 10 ** d
kap4, kap1, L4, L = up(out['k4']['kappa_upper']), up(out['k']['kappa_upper']), up(out['k4']['L_upper'], 4), up(out['k']['L_upper'], 4)
TW = len(sys.argv) > 8 and sys.argv[8] == 'twist'
KT = (arb(str(kap4)) + 2 * arb(str(kap1))) if not TW else arb('2.5') * arb(str(kap1)); G0 = (arb(str(L4)) + 2 * arb(str(L))) if not TW else 3 * arb(str(L))
PW = 1 if TW else 2; SW = SM if TW else 4
out['used'] = dict(kappa4=kap4, kappa1=kap1, kappa_tot=float(KT.upper()), L4=L4, L=L, G0=float(G0.upper()))
out['used']['mode'] = 'twist' if TW else 'slice'; out['used']['kappa_tot'] = float(KT.upper()); out['used']['G0'] = float(G0.upper())
print('(A) used', out['used'], flush=True)
# ---- (B) beta* upper bounds on NC coarse theta-cells ----
N, NC, NS = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); assert N % NC == 0
hs = PI / (2 * NS); sg = [hs * j for j in range(NS + 1)]
Fup, Slo = [], []
for j in range(NS):
    sb = cell(sg[j], sg[j + 1]); Fup.append(arb((sb.cos() ** PW * sb.sin()).upper())); Slo.append(arb(max(0.0, float(sb.sin().lower()))))
def beta_star(kp, G):
    """upper bound of beta*(kp, G); kp, G exact arbs (upper bounds of the cell values); lb increasing so e^{-lb} in [e^{-lb(s_{j+1})}, e^{-lb(s_j)}]."""
    s0 = G / kp; E = []
    for j in range(NS + 1):
        s = sg[j]
        lb = kp * s * s / 2 if (s < s0) == True or float(s.upper()) <= float(s0.lower()) else G * G / (2 * kp) + G * (s - s0)
        if not ((s < s0) == True or (s > s0) == True):   # undecided near the switch: take the smaller (min is valid: lb = int min(...) <= both)
            lb = arb(min(float((kp * s * s / 2).lower()), float((G * G / (2 * kp) + G * (s - s0)).lower())), 0) if False else None
            a1 = kp * s * s / 2; a2 = G * G / (2 * kp) + G * (s - s0); lb = a1.union(a2)
        E.append((-lb).exp())
    Nu = arb(0); Dl = arb(0)
    for j in range(NS):
        Nu += Fup[j] * arb(E[j].upper()); Dl += Slo[j] * arb(E[j + 1].lower())
    return min(1.0, float((Nu / Dl).upper()))
Bc = []
for c in range(NC):
    th = cell(PI * c / NC, PI * (c + 1) / NC); sn = th.sin(); cs = abs(th.cos())
    kp = arb((sn * sn * KT + sn * cs * G0).upper()); G = arb((sn * G0).upper())
    Bc.append(beta_star(kp, G) if float(kp.upper()) > 1e-12 else 1.0)
    if c % 128 == 0: print('(B) cell', c, 'theta', float(th.mid()), 'beta*<=', Bc[-1], 't=%.0fs' % (time.time() - t0), flush=True)
out['beta_star_max'] = max(Bc)
# ---- (C) fine cells: W = k_4 sin^2, f = l4^2 * beta*  (upper) ----
h = PI / N; cells = []; fmax = 0.0
for i in range(1, N + 1):
    th = cell(PI * (i - 1) / N, PI * i / N); x = th.cos(); K, Kx, _ = series(x, SW); sn2 = 1 - x * x
    l2 = abs(th.sin() * Kx / K) ** PW; f = arb(l2.upper()) * arb(str(Bc[(i - 1) // (N // NC)]))
    fmax = max(fmax, float(f.upper())); cells.append((K * sn2, f))
out['sup_theta_l4sqrtbeta_upper'] = math.sqrt(fmax)
print('(C) cells done; sup_theta l4^2 beta* <=', fmax, 'sqrt', math.sqrt(fmax), 't=%.0fs' % (time.time() - t0), flush=True)
bk = [arb(str(v)) for v in json.load(open(sys.argv[5]))]; nk = len(bk)
def bfun(i):
    q = arb(i) * (nk - 1) / N; k = min(nk - 2, (i * (nk - 1)) // N); t = q - k
    return bk[k] + t * (bk[k + 1] - bk[k])
bvals = [bfun(i) for i in range(N + 1)]
def certify(lam, use_b):
    a = arb(0); St = 1e-9
    for i in range(N, 0, -1):
        W, f = cells[i - 1]; M = (lam - f) * W
        P1 = -KT * PI * i / N; P2 = KT * (PI - PI * (i - 1) / N)
        St = max(1e-9, St)
        for _try in range(80):
            A = a + arb(0, (h * arb(St)).upper())
            if not use_b:
                sup = max((-A * P1).upper(), (-A * P2).upper()) + (-M).upper()
            else:
                bL, bR = bvals[i - 1], bvals[i]
                bb = bL.union(bR); bp = (bR - bL) / h
                Lc = A + bp; C = M - KT * bb
                if float(bb.lower()) > 0:
                    cand = [(bb * P1 * P1 + Lc * P1 + C).lower(), (bb * P2 * P2 + Lc * P2 + C).lower()]
                    v = -Lc / (2 * bb)
                    if not (float(v.lower()) > float(P2.upper()) or float(v.upper()) < float(P1.lower())):
                        cand.append((C - Lc * Lc / (4 * bb)).lower())
                else:
                    cand = [(Lc * P1 + C).lower(), (Lc * P2 + C).lower()]
                sup = -min(cand)
            if abs(float(sup)) <= St: break
            St = 2 * abs(float(sup))
        else:
            raise RuntimeError('no consistent slope at cell %d' % i)
        a = a - h * arb(sup); St = 1.5 * abs(float(sup))
    return a
out['runs'] = []
for Ls in sys.argv[4].split(','):
    lam = arb(Ls) ** 2 if not TW else arb(Ls)   # twist mode: first moment, LAM = L_eff directly
    for use_b in ((True, False) if Ls in sys.argv[7].split(',') else (True,)):
        try:
            a0 = certify(lam, use_b)
            rec = dict(L2=Ls, lam=float(lam.mid()), b='knots' if use_b else 'zero', a0_lower=float(a0.lower()), a0=a0.str(6), certified=bool(a0.lower() >= 0))
        except RuntimeError as e:
            rec = dict(L2=Ls, lam=float(lam.mid()), b='knots' if use_b else 'zero', certified=False, failure=str(e) + ' (a diverged; not certified)')
        out['runs'].append(rec); print('(D)', rec, 't=%.0fs' % (time.time() - t0), flush=True)
out.update(N=N, NC=NC, NS=NS, NA=NA, prec=ctx.prec, bknots=json.load(open(sys.argv[5])))
r = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(out, open(sys.argv[6], 'w'), indent=1); print('done', {k: v for k, v in out.items() if k not in ('runs', 'bknots')})
