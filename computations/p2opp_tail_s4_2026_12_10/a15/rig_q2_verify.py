"""A15 rigorous (arb, python-flint) verification of a quotient-sphere dual certificate (Lemma Q + Lemma Q-dual).
Claim certified: for every rho in C2(kappa, G0) on S^2 (log rho kappa-semi-convex along great circles, |grad log rho| <= G0), even in b1 and b2,
   int (LAM - f) w rho dA >= 0,   f = (K4'(b0)/K4(b0))^2 b1^2  (= l4(theta)^2 cos^2 s),  w = K4(b0) |b2|,
hence sup_c E[g^2 | c] <= LAM (Lemma D setting). Certificate W = a + b grad g, a = A e_al + C e_et, b >= 0 piecewise bilinear in (al, et) on the quarter
sphere b2 = cos al, b0 = sin al cos et, b1 = sin al sin et; checked: on every (adaptively split) subcell, an arb lower bound of
   div a + min_{|q|<=G0} [q.(a + grad b) + b|q|^2] - 2 kappa b + (LAM - f) w   is >= 0.
Field ranges on a subcell are exact (a bilinear function attains its extremes at the 4 corners; its partial derivatives are linear in the other variable).
Boundary data checked exactly: A = 0 on al = pi/2, C = 0 on et = 0, pi, A = C = 0 and b constant on rows i <= NPOLE, b >= 0.
v2 (16:45 PT): phi enclosure kept in arb end to end (no float rounding of |v| and b).
v3 (17:35 PT): vn from |va|_up, |ve|_up (v2 gave NaN when va^2 ball straddled 0; conservative, never unsound); NaN lower bounds now counted and reported.
v4 (18:10 PT): a subcell passes only if arb proves E >= 0 (not just float(E.lower()) >= 0). Use MAXDEPTH >= 10: the A15 v3 certificate has true margin ~1.7e-3 at equator nodes, which depth 6 cannot resolve.
Usage: rig_q2_verify.py cert.npz LAM_sqrt_list NSUB MAXDEPTH out.json"""
from flint import arb, ctx
import numpy as np, json, sys, time, resource
ctx.prec = 80; t0 = time.time()
z = json.load(open(sys.argv[1])) if sys.argv[1].endswith('.json') else np.load(sys.argv[1]); x = np.array(z['x'], dtype=float); NA = int(z['NA']); NE = int(z['NE']); NPOLE = int(z['NPOLE']); NSUB = int(sys.argv[3]); MAXD = int(sys.argv[4])
nn = (NA + 1) * (NE + 1); idx = lambda i, j: i * (NE + 1) + j
assert all(x[idx(NA, j)] == 0 for j in range(NE + 1))
assert all(x[nn + idx(i, 0)] == 0 and x[nn + idx(i, NE)] == 0 for i in range(NA + 1))
assert all(x[idx(i, j)] == 0 and x[nn + idx(i, j)] == 0 and x[2 * nn + idx(i, j)] == x[2 * nn] for i in range(NPOLE + 1) for j in range(NE + 1))
assert min(x[2 * nn:3 * nn]) >= 0
KT = arb('4.99448'); G0 = arb('9.9929')    # A14 rigorous upper bounds (kappa_4 + 2 kappa_1, L_4 + 2 L)
PI = arb.pi(); ha = PI / 2 / NA; he = PI / NE
w0 = arb(779) / 1000; coef = [(s + 1) * w0 ** (s * (s + 2)) for s in range(5)]
_U = [[1], [0, 2]]
for _s in range(2, 5):
    a_ = [0] + [2 * c for c in _U[-1]]; b_ = _U[-2] + [0] * (len(a_) - len(_U[-2])); _U.append([a_[k] - b_[k] for k in range(len(a_))])
PC = [arb(0)] * 5
for _s in range(5):
    for k, c in enumerate(_U[_s]): PC[k] = PC[k] + coef[_s] * c
DPC = [k * PC[k] for k in range(1, 5)]; DDPC = [k * DPC[k] for k in range(1, 4)]
def horner(cs, xx):
    r = arb(0)
    for c in reversed(cs): r = r * xx + c
    return r
def k4(xx):
    m = arb(xx.mid()); d = xx - m
    return horner(PC, m) + horner(DPC, xx) * d, horner(DPC, m) + horner(DDPC, xx) * d
def hull(vals):
    lo = min(float(v.lower()) for v in vals); hi = max(float(v.upper()) for v in vals)
    return arb((lo + hi) / 2, (hi - lo) / 2) + arb(0, 1e-15 * (1 + max(abs(lo), abs(hi))))
X = [arb(float(v)) for v in x]
def field(i, j, off):
    F00, F10, F01, F11 = X[off + idx(i, j)], X[off + idx(i + 1, j)], X[off + idx(i, j + 1)], X[off + idx(i + 1, j + 1)]
    return F00, F10, F01, F11
def bil(F, u, v): F00, F10, F01, F11 = F; return F00 * (1 - u) * (1 - v) + F10 * u * (1 - v) + F01 * (1 - u) * v + F11 * u * v
def du_(F, v): F00, F10, F01, F11 = F; return ((F10 - F00) * (1 - v) + (F11 - F01) * v) / ha
def dv_(F, u): F00, F10, F01, F11 = F; return ((F01 - F00) * (1 - u) + (F11 - F10) * u) / he
GU = arb('9.993')   # exact-decimal ball strictly above G0 = 9.9929; only G >= G0 matters (phi decreasing in G)
assert GU > G0
def Elower(i, j, u0, u1, v0, v1, LAM, FA, FC, FB, zeroAC, constB):
    cu = [(u0, v0), (u1, v0), (u0, v1), (u1, v1)]
    U = arb((u0 + u1) / 2, (u1 - u0) / 2); V = arb((v0 + v1) / 2, (v1 - v0) / 2)
    al = ha * (i + U); et = he * (j + V); sa = al.sin(); ca = al.cos()
    b0 = sa * et.cos(); b1 = sa * et.sin(); K, Kx = k4(b0); f = (Kx / K) ** 2 * b1 * b1; wgt = K * ca
    bv = hull([bil(FB, arb(a), arb(b)) for a, b in cu])
    if constB: bal = bet = arb(0)
    else: bal = hull([du_(FB, arb(v0)), du_(FB, arb(v1))]); bet = hull([dv_(FB, arb(u0)), dv_(FB, arb(u1))])
    if zeroAC:
        div = arb(0); va = bal; ve = bet / sa if not constB else arb(0)
    else:
        Av = hull([bil(FA, arb(a), arb(b)) for a, b in cu]); dA = hull([du_(FA, arb(v0)), du_(FA, arb(v1))]); dC = hull([dv_(FC, arb(u0)), dv_(FC, arb(u1))])
        va = hull([bil(FA, arb(a), arb(b)) + du_(FB, arb(b)) for a, b in cu]); Cv = hull([bil(FC, arb(a), arb(b)) for a, b in cu])
        div = ca / sa * Av + dA + dC / sa; ve = Cv + bet / sa
    # phi(v,b) = min_{|q|<=G} q.v + b|q|^2 is decreasing in |v|, increasing in b and decreasing in G, so phi >= phi(vn, blo; GU) with vn >= |v|, blo <= b, GU >= G0.
    # -vn^2/(4 blo) (blo > 0) is always a lower bound (unconstrained min); -GU vn + blo GU^2 is exact only when vn >= 2 blo GU (checked rigorously).
    vn = (arb(va.abs_upper()) ** 2 + arb(ve.abs_upper()) ** 2).sqrt() if not constB or not zeroAC else arb(0)   # v3: |va|,|ve| upper bounds (v2 took sqrt of a ball straddling 0 -> NaN -> spurious reject)
    vn = arb(vn.upper())
    blo = bv.lower(); blo = blo if blo > 0 else arb(0)
    if vn >= 2 * blo * GU: phi = -GU * vn + blo * GU ** 2
    else: phi = -(vn ** 2) / (4 * blo)   # here blo > 0 necessarily (else vn >= 0 = 2 blo GU holds)
    E = div + phi - 2 * KT * bv + (LAM - f) * wgt
    lo = float(E.lower())
    if lo != lo: return -float('inf')
    if lo >= 0 and not (E >= 0): return -1e-300   # v4: acceptance decided in arb (float rounding of a tiny negative lower bound to -0.0 cannot pass)
    return lo
def check(LAM):
    worst = None; nbad = 0; nsub = 0; maxdepth = 0
    for i in range(NA):
        for j in range(NE):
            FA, FC, FB = field(i, j, 0), field(i, j, nn), field(i, j, 2 * nn)
            zeroAC = all(float(v) == 0 for v in [x[idx(i + a, j + b)] for a in (0, 1) for b in (0, 1)] + [x[nn + idx(i + a, j + b)] for a in (0, 1) for b in (0, 1)])
            constB = len(set(float(x[2 * nn + idx(i + a, j + b)]) for a in (0, 1) for b in (0, 1))) == 1
            stack = [(p / NSUB, (p + 1) / NSUB, q / NSUB, (q + 1) / NSUB, 0) for p in range(NSUB) for q in range(NSUB)]
            while stack:
                u0, u1, v0, v1, dep = stack.pop(); nsub += 1
                lo = Elower(i, j, u0, u1, v0, v1, LAM, FA, FC, FB, zeroAC, constB)
                if lo >= 0:
                    if worst is None or lo < worst[0]: worst = (lo, i, j, u0, v0, dep)
                    maxdepth = max(maxdepth, dep); continue
                if dep >= MAXD:
                    nbad += 1
                    if worst is None or lo < worst[0]: worst = (lo, i, j, u0, v0, dep)
                    continue
                um, vm = (u0 + u1) / 2, (v0 + v1) / 2
                stack += [(u0, um, v0, vm, dep + 1), (um, u1, v0, vm, dep + 1), (u0, um, vm, v1, dep + 1), (um, u1, vm, v1, dep + 1)]
    return worst, nbad, nsub, maxdepth
out = dict(cert=sys.argv[1], NA=NA, NE=NE, NPOLE=NPOLE, NSUB=NSUB, MAXDEPTH=MAXD, prec=ctx.prec, kappa=str(KT), G0=str(G0), runs=[])
for Ls in sys.argv[2].split(','):
    LAM = arb(Ls) ** 2; worst, nbad, nsub, md = check(LAM)
    rec = dict(L=Ls, worst=list(worst), n_bad_subcells=nbad, n_subcells=nsub, max_depth_used=md, certified=(nbad == 0))
    out['runs'].append(rec); print(rec, 't=%.0fs' % (time.time() - t0), flush=True)
r = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(out, open(sys.argv[5], 'w'), indent=1)
