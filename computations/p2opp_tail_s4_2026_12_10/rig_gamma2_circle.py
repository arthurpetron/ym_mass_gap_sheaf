
"""Rigorous (arb + rigorous lookup tables) per-great-circle bound for gamma2_4 (Addendum 6).
|J2| <= int |k>(c0^-1 u)| |k>(c1^-1 u)| psi(u) du,  psi = k(c2^-1 u) k(c3^-1 u)  (two kernels).
Decompose S^3 into great circles through c0: u = cos t c0 + sin t omega, t in [-pi,pi), dmu = (1/2) sin^2 t dt domega.
On each circle psi is smooth periodic with (log psi)'' >= -kappa, kappa = 2 kappa1, kappa1 <= 1.66872 (rig_gamma4.json),
and cos d(u,c1) = r cos(t - phi), (r,phi) in [0,1]x[0,pi]  (phi -> -phi via t -> -t).
Lemma P (periodic verification): beta > 0, a piecewise C^1 with a(pi) <= a(-pi) and a' >= kappa beta + a^2/(4 beta) - M  ==>
int_{-pi}^{pi} M psi dt >= 0 for all such psi.   Here M = (gam k0 k1 - |k>0| |k>1|) sin^2 t.
Design: float Riccati lap at the cell centre (gamma GF < gam, kappa*1.03). Check: purely local, per t-cell, in arb, with
K = k and |Kg| = |k_>| bounded via an arb-built table over x-bins (range min/max by sparse tables)."""
from flint import arb, ctx
import numpy as np, sys, json, time, resource, math
ctx.prec = 64
t_start = time.time()
GAM = sys.argv[1] if len(sys.argv) > 1 else '0.001'
N = int(sys.argv[2]) if len(sys.argv) > 2 else 2400
OUT = sys.argv[3] if len(sys.argv) > 3 else 'rig_gamma2_circle.json'
MAXDEPTH = int(sys.argv[4]) if len(sys.argv) > 4 else 12
gam = arb(GAM); gamf = float(GAM)
GF = float(sys.argv[5]) if len(sys.argv) > 5 else 0.6*gamf
KF = float(sys.argv[6]) if len(sys.argv) > 6 and sys.argv[6] != 'NOADAPT' else 1.5
w = arb(779)/1000; SM = 24; S = 4
coef = [(s+1)*w**(s*(s+2)) for s in range(SM+1)]
tail = arb(0, (sum(arb((s+1)**2)*w**(s*(s+2)) for s in range(SM+1, SM+40))*2).upper())
def ser(x):
    U0, U1 = x*0+1, 2*x
    K = coef[0]*U0 + coef[1]*U1; Kg = x*0
    for s in range(2, SM+1):
        U2 = 2*x*U1 - U0; K += coef[s]*U2
        if s > S: Kg += coef[s]*U2
        U0, U1 = U1, U2
    return K + tail, Kg + tail
# ---------- rigorous tables over x-bins ----------
NB = 1 << 15; binw = 2.0/NB
Kmin = np.empty(NB); Gmax = np.empty(NB)
for b in range(NB):
    lo = arb(-1) + arb(b)*arb(2)/NB; hi = arb(-1) + arb(b+1)*arb(2)/NB
    x = (lo+hi)/2 + arb(0, ((hi-lo)/2).upper())
    K, Kg = ser(x)
    Kmin[b] = float(K.lower()); Gmax[b] = float(abs(Kg).upper())
assert Kmin.min() > 0
Kmin *= (1 - 1e-12); Gmax = Gmax*(1 + 1e-12) + 1e-300     # outward against float conversion
def sparse(a, f):
    T = [a]; j = 1
    while (1 << j) <= len(a):
        p = T[-1]; T.append(f(p[:len(a)-(1<<j)+1], p[(1<<(j-1)):(1<<(j-1))+len(a)-(1<<j)+1])); j += 1
    return T
TKmin = sparse(Kmin, np.minimum); TGmax = sparse(Gmax, np.maximum)
def query(T, i, j, f):   # inclusive bin range
    L = j - i + 1; k = L.bit_length() - 1
    return f(T[k][i], T[k][j - (1 << k) + 1])
def bins(xb):
    lo = float(xb.lower()) - 1e-15; hi = float(xb.upper()) + 1e-15
    i = max(0, min(NB-1, int(math.floor((lo + 1)/binw)))); j = max(0, min(NB-1, int(math.floor((hi + 1)/binw))))
    return i, j
def KG(xb):
    i, j = bins(xb)
    return query(TKmin, i, j, min), query(TGmax, i, j, max)
print('tables built t=%.0fs' % (time.time()-t_start), flush=True)
kap = 2*arb('1.66872')
PI = arb.pi()
def ball(lo, hi): return (lo+hi)/2 + arb(0, ((hi-lo)/2).upper())
# non-uniform t-grid on [-pi, pi]: base N cells, cells with |t| < TREF refined by factor RF (a moves fast near c0)
TREF = 0.45; RF = int(sys.argv[7]) if len(sys.argv) > 7 and sys.argv[7] != 'NOADAPT' else 8
base = np.linspace(-np.pi, np.pi, N+1)
tn = [base[0]]
for i in range(N):
    m = RF if abs(0.5*(base[i]+base[i+1])) < TREF else 1
    for j in range(1, m+1): tn.append(base[i] + (base[i+1]-base[i])*j/m)
tn = np.array(tn); NC = len(tn) - 1
Tn = [-PI] + [arb(float(x)) for x in tn[1:-1]] + [PI]
TB = []; H = []; K0l = []; G0u = []; S2 = []
for i in range(NC):
    tb = ball(Tn[i], Tn[i+1]); TB.append(tb); H.append(Tn[i+1] - Tn[i])
    km, gm = KG(tb.cos()); K0l.append(arb(km)); G0u.append(arb(gm)); S2.append(tb.sin()**2)
# ---------- float design ----------
wf = 0.779
def kxf(x, lo=0):
    x = np.clip(x, -1, 1); tot = np.zeros_like(x); a = np.ones_like(x); b = 2*x
    for s in range(31):
        if s == 0: U = a
        elif s == 1: U = b
        else: a, b = b, 2*x*b - a; U = b
        if s >= lo: tot += (s+1)*wf**(s*(s+2))*U
    return tot
tf = 0.5*(tn[1:] + tn[:-1]); hf = np.diff(tn)
k0f = kxf(np.cos(tf)); g0f = kxf(np.cos(tf), 5); s2f = np.sin(tf)**2
kapf = 2*1.66872
BETAS = np.geomspace(1e-7, 3e-2, 24)
def float_params(rc, pc, GF, KF):
    x1 = rc*np.cos(tf - pc); M = GF*k0f*kxf(x1)*s2f - np.abs(g0f*kxf(x1, 5))*s2f
    q = (M[None,:] - KF*kapf*BETAS[:,None])/(4*BETAS[:,None])
    sq = np.sqrt(np.abs(q)); x = sq*hf[None,:]; pos = q > 0
    c = np.where(pos, np.cosh(x), np.cos(x)); sn = np.where(pos, np.sinh(x), np.sin(x))
    m11 = c; m12 = np.where(sq > 0, sn/np.maximum(sq, 1e-300), hf[None,:]); m21 = np.where(pos, sq*sn, -sq*sn); m22 = c
    def lap(z, keep=False):
        alive = np.ones(len(z), bool); zs = [z]
        for i in range(NC):
            den = m11[:,i] + m12[:,i]*z; alive &= den > 0
            z = np.where(alive, (m21[:,i] + m22[:,i]*z)/np.where(alive, den, 1), 0.0)
            if keep: zs.append(z)
        return z, alive, zs
    z = np.sqrt(np.maximum(q.max(1), 0)) + 10.0; alive = np.ones(len(BETAS), bool)
    for k in range(6):
        z, al, _ = lap(z); alive &= al
    z0 = z - 1e-3*(1 + np.abs(z))
    zN, al, zs = lap(z0, keep=True)
    good = alive & al & (zN > z0)
    Z = np.array(zs); out = []
    for j in np.where(good)[0]:
        a = -4*BETAS[j]*Z[:,j]
        if a[-1] < a[0]: out.append((float(BETAS[j]), a))
    return out
def arb_check(r0, r1, p0, p1, beta, an):
    P1 = PI if abs(p1 - math.pi) < 1e-12 else arb(p1)      # exact pi at the top edge (float pi < pi)
    rb = ball(arb(r0), arb(r1)); pb = ball(arb(p0), P1); be = arb(beta)
    assert len(an) == NC + 1
    if not float(an[-1]) < float(an[0]): return False
    for i in range(NC):
        aL, aR = arb(float(an[i])), arb(float(an[i+1]))
        slope = (aR - aL)/H[i]
        Aenc = ball(arb(min(float(an[i]), float(an[i+1]))), arb(max(float(an[i]), float(an[i+1]))))
        k1m, g1M = KG(rb*(TB[i] - pb).cos())
        Ml = gam*K0l[i]*arb(k1m)*S2[i] - G0u[i]*arb(g1M)*S2[i]
        if not (slope - kap*be - Aenc*Aenc/(4*be) + Ml).lower() >= 0: return False
    return True
DESIGNS = [(GF, KF), (0.75*gamf, 1.2), (0.85*gamf, 1.08), (0.92*gamf, 1.04)]
def try_cell(r0, r1, p0, p1):
    for (gf, kf) in DESIGNS:
        cands = float_params((r0+r1)/2, (p0+p1)/2, gf, kf)
        order = sorted(range(len(cands)), key=lambda j: abs(j - (len(cands)-1)/2))
        for j in order:
            beta, an = cands[j]
            if arb_check(r0, r1, p0, p1, beta, an): return True, dict(beta=beta, a_init=float(an[0]), a_end=float(an[-1]), GF=gf, KF=kf)
    return False, None
if __name__ == '__main__' and 'NOADAPT' not in sys.argv:
    queue = [(r0, r0+0.25, p0*math.pi/8, (p0+1)*math.pi/8, 0) for r0 in (0, 0.25, 0.5, 0.75) for p0 in range(8)]
    done = []; failed = []; n = 0
    while queue:
        r0, r1, p0, p1, d = queue.pop()
        ok, info = try_cell(r0, r1, p0, p1); n += 1
        if ok: done.append([r0, r1, p0, p1, d, info['beta'], info['a_init'], info['a_end'], info['GF'], info['KF']])
        elif d < MAXDEPTH:
            rm, pm = (r0+r1)/2, (p0+p1)/2
            if (r1 - r0) >= (p1 - p0)/4: queue += [(r0, rm, p0, p1, d+1), (rm, r1, p0, p1, d+1)]
            else: queue += [(r0, r1, p0, pm, d+1), (r0, r1, pm, p1, d+1)]
        else:
            failed.append([r0, r1, p0, p1, d])
        if n % 50 == 0:
            print('tried %d certified %d failed %d queue %d  t=%.0fs' % (n, len(done), len(failed), len(queue), time.time()-t_start), flush=True)
    area = sum((c[1]-c[0])*(c[3]-c[2]) for c in done)
    out = dict(gamma2=GAM, N=N, NC=NC, TREF=TREF, RF=RF, GF=GF, KF=KF, kappa='2*1.66872', NB=NB, certified_cells=len(done), failed_cells=failed,
               area_certified=area, area_total=math.pi, complete=(not failed) and abs(area - math.pi) < 1e-9, cells=done,
               cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
    json.dump(out, open(OUT, 'w'))
    print('RESULT gamma2', GAM, 'complete', out['complete'], 'cells', len(done), 'failed', len(failed), 'area', area, 'cpu %.0f rss %.0f' % (out['cpu_s'], out['maxrss_MiB']))
