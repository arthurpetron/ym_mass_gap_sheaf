"""Phase 4 sweep variant of tube2: g0 on G=80 grid, Hessian lower bound from a coarse GH grid (lam term is minor).
Phase 3 (a)+(b): tube via exact second-order transverse jet.  p(x) = P_c(x)/s0 = c|u0|^2 - sum_{k>=1}|s_k/s0||u_k|^2 - eta NORM2.
On the slice (phi1 = 0): g0(phi) = p(s(phi)) and the 8x8 transverse Hessian H(phi) of v -> p(at(s(phi), v)) are trig polynomials
of degree <= 4 per variable.  H is sampled on a 9^3 grid by central differences (eps = 1e-4; FD error <= c M4 eps^2/12 per entry),
interpolated exactly (degree <= 4), and bounded on a fine grid with coefficient-sum Lipschitz bounds.  Along every transverse ray
g(t) >= g0 + lam_min t^2/2 - c M4 t^4/24 (g even).  Largest certified r with this >= 0 for all phi.  STATUS: rigorous modulo the
float spectral data (same as slice certificates)."""
import numpy as np, sys, json, time, itertools
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
a, b, c, tag = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
mom = json.load(open('results/moments.json')); M4 = mom['M_over_cs0']['4']
K = Kern([(np.pi / 2 + a, np.pi / 2 + b)] * 7, cut=1e-9); eta = 5e-9 + 1e-9 * 2
def p(Q):
    hh, tl, u2 = K.h(Q.reshape(-1, 16)); return c * u2 - hh * u2 - eta * K.NORM2
def sl(ph):            # ph (N,3) -> slice points (N,4,4)
    A = np.concatenate([np.zeros((len(ph), 1)), ph], 1); Q = np.zeros((len(ph), 4, 4)); Q[:, :, 2] = np.cos(A); Q[:, :, 3] = np.sin(A); return Q
def at(base, v):
    nv = np.linalg.norm(v, axis=-1, keepdims=True); return np.cos(nv) * base + np.where(nv > 0, np.sin(nv) / np.where(nv > 0, nv, 1), 1) * v
E = []
for l in range(4):
    for cc in range(2): e = np.zeros((4, 4)); e[l, cc] = 1; E.append(e)
E = np.array(E)
n9 = 9; g9 = np.arange(n9) * 2 * np.pi / n9; PH9 = np.array(list(itertools.product(g9, g9, g9))); S9 = sl(PH9)
eps = 1e-4; p0 = p(S9); Hs = np.zeros((len(S9), 8, 8))
for i in range(8):
    pp = p(at(S9, E[i][None] * eps)); Hs[:, i, i] = 2 * (pp - p0) / eps ** 2          # even: p(+e)=p(-e)
for i in range(8):
    for j in range(i + 1, 8):
        v1 = p(at(S9, ((E[i] + E[j]) / np.sqrt(2))[None] * eps)); v2 = p(at(S9, ((E[i] - E[j]) / np.sqrt(2))[None] * eps))
        Hs[:, i, j] = Hs[:, j, i] = (v1 - v2) / eps ** 2        # u^T H u = 2(p(eps u)-p0)/eps^2 for u=(ei+-ej)/sqrt2 -> difference = 2 H_ij
fd_err = c * M4 * eps ** 2 / 12 * 2 + 4e-15 * 20 / eps ** 2    # per diagonal/offdiag entry (crude, includes rounding)
# coefficients (exact degree-4 trig interpolation on 9 points per axis)
C = np.fft.fftn(Hs.reshape(n9, n9, n9, 8, 8), axes=(0, 1, 2)) / n9 ** 3
mm = np.fft.fftfreq(n9, 1 / n9); MM = np.abs(mm)[:, None, None] + np.abs(mm)[None, :, None] + np.abs(mm)[None, None, :]
Lip = (np.abs(C) * MM[..., None, None]).sum((0, 1, 2))           # per-entry |dH_ij| <= Lip_ij * |dphi|_inf
Lam_interp = 2.4 ** 3                                             # Lebesgue constant bound for 9-pt trig interpolation per axis
# fine grid evaluation of H and g0
G = int(sys.argv[5]) if len(sys.argv) > 5 else 48; gG = np.arange(G) * 2 * np.pi / G
def evalH(ph):
    Eexp = np.exp(1j * (ph[:, 0, None] * mm[None]))[:, :, None, None] * np.exp(1j * ph[:, 1, None] * mm[None])[:, None, :, None] * np.exp(1j * ph[:, 2, None] * mm[None])[:, None, None, :]
    return np.real(np.einsum('nabc,abcij->nij', Eexp, C))
Cg = np.fft.fftn(p0.reshape(n9, n9, n9)) / n9 ** 3; Lg = float((np.abs(Cg) * MM).sum()); M2g = float((np.abs(Cg) * MM ** 2).sum())
t0 = time.process_time(); GH = 24; gH = np.arange(GH) * 2 * np.pi / GH; PHH = np.array(list(itertools.product(gH, gH, gH)))
lamH = np.concatenate([np.linalg.eigvalsh(evalH(PHH[i:i + 2000]))[:, 0] for i in range(0, len(PHH), 2000)])
HerrH = np.sqrt(((Lip * np.pi / GH) ** 2).sum()) + 8 * Lam_interp * fd_err; lamLO = float(lamH.min() - HerrH)
PHG = np.array(list(itertools.product(gG, gG, gG))); lam = []; g0 = []; g0lo = []; rad = np.pi / G
for c0 in range(0, len(PHG), 4000):
    ph = PHG[c0:c0 + 4000]; lam.append(np.full(len(ph), lamLO))
    ex = [np.exp(1j * ph[:, k, None] * mm[None]) for k in range(3)]
    Ef = ex[0][:, :, None, None] * ex[1][:, None, :, None] * ex[2][:, None, None, :]
    val = np.real(np.einsum('nabc,abc->n', Ef, Cg)); g0.append(val)
    grad = sum(np.abs(np.real(np.einsum('nabc,abc->n', Ef, Cg * 1j * mm.reshape(sh)))) for sh in [(9, 1, 1), (1, 9, 1), (1, 1, 9)])
    g0lo.append(val - grad * rad - 0.5 * M2g * rad ** 2)
lam = np.concatenate(lam); g0 = np.concatenate(g0); g0lo_ = np.concatenate(g0lo)
chk = float(np.abs(g0[:50] - p(sl(PHG[:50]))).max())                                                   # sup-norm distance to nearest grid point
Herr = 0.0   # Frobenius bound on |H(phi) - H_grid| + FD/interp error
lam_lo = lam - Herr; g0_lo = g0lo_ - 1e-9
def ok(r):
    # min over t in [0, r] of g0 + lam t^2/2 - c M4 t^4/24 (concave in t^2 when lam<0... check endpoints & stationary point)
    T = np.linspace(0, r, 41)[None, :]
    v = g0_lo[:, None] + 0.5 * lam_lo[:, None] * T ** 2 - c * M4 * T ** 4 / 24
    return v.min() > 0
lo, hi = 0.0, 0.2
for _ in range(30):
    mid = (lo + hi) / 2
    if ok(mid): lo = mid
    else: hi = mid
# grid in t is fine enough? stationarity: f(t2)=g0+lam t2/2-k t2^2 concave in t2 -> min at endpoints; checked exactly at t=0 and t=r
out = dict(tag=tag, G=G, c=c, r_certified=lo, Herr=float(Herr), fd_err=float(fd_err), Lg=Lg, g0_min=float(g0.min()), g0_lo_min=float(g0_lo.min()),
           lamLO=lamLO, HerrH=float(HerrH), a=a, b=b, t_grid=time.process_time() - t0, M4=M4, interp_check=chk)
print(json.dumps(out), flush=True); json.dump(out, open(f'results/tube3/{tag}.json', 'w'), indent=1); res('end')
