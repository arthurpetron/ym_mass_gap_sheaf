"""A123 (a123_iso.py): 2-variable Perron isolation of T_00 on the closed polydisc-box |Re w_j| <= rho, |Im w_j| <= rho (w = z - t*, t* = C1 centre), via
REAL-centred second-order Taylor cells (proved lemma below + rigorous* (float64) evaluation).  Cells: real centres t_c on a grid of half-width h covering [t*-rho, t*+rho]^2,
each cell carries the FULL imaginary range |Im w_j| <= rho, so |w_j - t_cj| <= r = sqrt(h^2 + rho^2).
At real t_c: A = T(t_c) Hermitian (T_{-k} = T_k^H), top eigpair (lam0, v), lam1; Dj = d_j T(t_c) Hermitian, Djl = d_j d_l T(t_c) Hermitian (exact Fourier sums).
T(t_c + u) = A + sum u_j Dj + 1/2 sum u_j u_l Djl + R3, ||R3|| <= e3 = sum_85 ||T_k|| (e^{|k|_1 r} - 1 - |k|_1 r - (|k|_1 r)^2/2).
In basis (v, Q): Im u_j Dj is anti-Hermitian -> drops out of Re of (1,1) and of Re W(QQ):
 mu0' = lam0 - h sum|v^H Dj v| - s2 - e3 <= Re a ;  mu1' = lam1 + h sum ||Dj|| + s2 + e3 >= Re W(T_QQ), s2 = r^2/2 (||D00|| + 2||D01|| + ||D11||);
 off-diagonal (both sides, Dj Hermitian): beta = r (||Q D0 v|| + ||Q D1 v||) + s2 + e3.
Lemma (Schur complement on the line Re zeta = c = (mu0'+mu1')/2): if g' = mu0' - mu1' > 2 beta then no eigenvalue of T(z) on the line for every z in the cell; at w = t_c (in the cell)
T is Hermitian with exactly one eigenvalue right of the line; convex cell => exactly one (simple) eigenvalue right of the line on the whole cell. On overlaps it is the unique max-Re eigenvalue,
so lam0(z), P0(z), s0 = lam0^7 are holomorphic on the union (connected, covers the closed polydisc |w_j| <= rho).  Moreover X = Re lam0 - mu1' >= X+ = (g' + sqrt(g'^2 - 4 beta^2))/2 (continuity
from w = t_c, larger root), and with x = Qv-part of right eigvec, y = of left: ||x||, ||y|| <= beta / X+, so ||P0|| <= (1 + (beta/X+)^2) / (1 - (beta/X+)^2).  U(1)-false."""
import numpy as np, os, sys, json, math, time, resource, scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time(); TK = '/tmp/ym35/a120/Tk'; PI = math.pi
rho = float(eval(sys.argv[1])); NC = int(sys.argv[2]); NM = sys.argv[3]
P = json.load(open(os.path.join(HERE, 'a120_tk.json'))); n = P['size']
half = [tuple(int(x) for x in k.split(',')) for k in P['normT_k']]; nrm = {tuple(int(x) for x in k.split(',')): v for k, v in P['normT_k'].items()}
allk = []
for k in half:
    allk.append((k, nrm[k]))
    if k != (0, 0): allk.append(((-k[0], -k[1]), nrm[k]))
assert len(allk) == 85
ts = (3 * PI / 4 + PI / 128, PI / 128); h = rho / NC; r = math.hypot(h, rho)
e3 = sum(v * (math.exp((abs(k[0]) + abs(k[1])) * r) - 1 - (abs(k[0]) + abs(k[1])) * r - ((abs(k[0]) + abs(k[1])) * r) ** 2 / 2) for k, v in allk)
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def build(t):
    M = {nm: np.zeros((n, n), complex) for nm in ('A', 'D0', 'D1', 'D00', 'D01', 'D11')}
    for k in half:
        X = np.fromfile(os.path.join(TK, f'T_{k[0]}_{k[1]}.bin'), dtype=np.complex128).reshape(n, n)
        for kk, Y in ((k, X),) + ((((-k[0], -k[1]), None),) if k != (0, 0) else ()):
            ph = np.exp(1j * (kk[0] * t[0] + kk[1] * t[1]))
            for nm, w in (('A', 1), ('D0', 1j * kk[0]), ('D1', 1j * kk[1]), ('D00', -kk[0] * kk[0]), ('D01', -kk[0] * kk[1]), ('D11', -kk[1] * kk[1])):
                if w == 0: continue
                if Y is None: M[nm] += (w * ph) * X.conj().T
                else: M[nm] += (w * ph) * X
        del X
    for nm in M: M[nm] = 0.5 * (M[nm] + M[nm].conj().T)
    return M
def hn(X): e = sl.eigvalsh(X); return float(max(abs(e[0]), abs(e[-1]))), e
cells = []
for i0 in range(NC):
    for i1 in range(NC):
        cells.append((ts[0] - rho + (2 * i0 + 1) * h, ts[1] - rho + (2 * i1 + 1) * h))
print('rho', rho, 'h', h, 'r', r, 'e3', e3, 'cells', len(cells), flush=True)
out = []
for t in cells:
    tc = time.time(); M = build(t); A = M.pop('A'); asym = 0.0
    w, V = sl.eigh(A); lam0, lam1 = float(w[-1]), float(w[-2]); v = V[:, -1]; nA = float(max(abs(w[0]), abs(w[-1]))); del V
    nD = {}; dl = {}; cq = {}
    for nm in ('D0', 'D1'):
        X = M[nm]; nD[nm], _ = hn(X); Xv = X @ v; dl[nm] = float(np.vdot(v, Xv).real); cq[nm] = float(np.linalg.norm(Xv - np.vdot(v, Xv) * v))
    for nm in ('D00', 'D01', 'D11'): nD[nm], _ = hn(M[nm])
    del M
    s2 = r * r / 2 * (nD['D00'] + 2 * nD['D01'] + nD['D11'])
    mu0 = lam0 - h * (abs(dl['D0']) + abs(dl['D1'])) - s2 - e3; mu1 = lam1 + h * (nD['D0'] + nD['D1']) + s2 + e3
    beta = r * (cq['D0'] + cq['D1']) + s2 + e3; g = mu0 - mu1; ok = g > 2 * beta
    Xp = (g + math.sqrt(g * g - 4 * beta * beta)) / 2 if ok else None; rat = beta / Xp if ok else None
    P0b = (1 + rat ** 2) / (1 - rat ** 2) if ok and rat < 1 else None
    Tb = nA + r * (nD['D0'] + nD['D1']) + s2 + e3
    rec = dict(t=list(t), lam0=lam0, lam1=lam1, normA=nA, dlam=dl, normD=nD, cQ=cq, s2=s2, e3=e3, mu0p=mu0, mu1p=mu1, beta=beta, gap_p=g, ok=ok, margin=g - 2 * beta,
               Re_lam0_lb=(mu1 + Xp) if ok else None, P0_norm_ub=P0b, T00_norm_ub=Tb, wall=time.time() - tc)
    out.append(rec); print(json.dumps(rec), 'rss', rss(), 'memavail', mem(), round(time.time() - t00), flush=True)
oks = all(o['ok'] for o in out)
res = dict(rho=rho, h=h, r=r, e3=e3, n_cells=len(cells), certified=oks, min_margin=min(o['margin'] for o in out), min_Re_lam0_lb=min(o['Re_lam0_lb'] or 0 for o in out),
           max_P0_norm_ub=max(o['P0_norm_ub'] or 1e99 for o in out), max_T00_norm_ub=max(o['T00_norm_ub'] for o in out), max_beta=max(o['beta'] for o in out),
           maxrss_MiB=rss(), wall_s=time.time() - t00)
json.dump(dict(summary=res, cells=out), open(os.path.join(HERE, f'a123_iso_{NM}.json'), 'w'), indent=0); print(json.dumps(res), 'DONE', flush=True)
