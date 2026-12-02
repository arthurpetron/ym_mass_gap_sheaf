"""Slice certificate for the one-point CS function h at a static twist.
On the off-diagonal slice z_a = (0,0,cos phi_a, sin phi_a) every PW function is a trig polynomial of degree <= 2 in phi_a,
so with phi_1 = 0 (collective U(1)):  D(phi) = s0 |u0|^2  and  N(phi) = sum_{k>=1} |s_k| |u_k|^2 + eta*NORM2
are trig polynomials of degree <= 4 per variable in (phi_2, phi_3, phi_4).  We certify  P_c = c D - N >= 0  on the 3-torus by
a grid + second-order Taylor remainder bound, which gives  sup_slice h <= c  for  h = (N - eta NORM2)/D  +  (eta part).
Inputs (float eigen-data, kept modes |s_k| >= cut s0) are fixed finite data; the matrix inequality  -Q <= B - s0 u0 u0^* <= Q
with Q = Kh(V|L|^7V^* + eta I)Kh is checked separately (spec_verify.py).  Float evaluation; rounding error bounded crudely
(1e-12 * sum|p_m|) and added.  STATUS: rigorous for the float-defined (Q, u0) and the slice only."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
a, b, c, ng, tag = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
eta_rel = float(sys.argv[6]) if len(sys.argv) > 6 else 2e-9
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-9); t0 = time.time()
# per-link Fourier coefficients of the 14 PW functions on the slice
L8 = 8; ph = np.arange(L8) * 2 * np.pi / L8; q = np.zeros((L8, 4)); q[:, 2] = np.cos(ph); q[:, 3] = np.sin(ph)
vals = FP.phis(q)                                  # (8,14)
F = np.fft.fft(vals, axis=0) / L8                  # F[m] coefficient of e^{i m phi}, m mod 8
assert np.abs(F[[3, 4, 5]]).max() < 1e-13, np.abs(F[[3, 4, 5]]).max()
ms = [-2, -1, 0, 1, 2]; Fm = np.array([F[m % L8] for m in ms])   # (5,14)
F1 = Fm.sum(0)                                     # link 1 at phi_1 = 0: sum over m1
def coeffs(vec):                                   # vec: full 14^4 vector (Kh v_k already inside U)
    X = vec.reshape((d,) * 4)
    return np.einsum('abcd,a,mb,nc,pd->mnp', X, F1, Fm, Fm, Fm, optimize=True)   # (5,5,5) coefficients for m2,m3,m4
G = 2 * ng                                          # evaluation grid: phi = 2 pi j / G (fine), with half-spacing pi/G
def on_grid(C5):                                    # (5,5,5) coeffs, m in -2..2 -> values on G^3 grid
    A = np.zeros((G, G, G), complex)
    for i, m in enumerate(ms):
        for j, n_ in enumerate(ms):
            for k, p in enumerate(ms): A[m % G, n_ % G, p % G] = C5[i, j, k]
    return np.fft.ifftn(A) * G ** 3
Nv = 0; Dv = None
for key, I, U, s, W in K.modes:
    for col in range(U.shape[1]):
        vec = np.zeros(n, complex); vec[I] = U[:, col]
        u = on_grid(coeffs(vec)); w = np.abs(u) ** 2
        if key == (0, 0) and col == 0: Dv = K.s0 * w
        else: Nv = Nv + abs(s[col]) * w
eta = eta_rel * K.s0; Nv = Nv + eta * K.NORM2
P = c * Dv - Nv
# exact coefficients of P (degree <= 4 per variable; G >= 9 so the DFT recovers them exactly up to rounding)
Pc = np.fft.fftn(P) / G ** 3
mm = np.fft.fftfreq(G, 1 / G); MM = np.abs(mm)[:, None, None] + np.abs(mm)[None, :, None] + np.abs(mm)[None, None, :]
alias = np.abs(Pc[MM > 12]).max() if (MM > 12).any() else 0.0
big = (np.abs(mm)[:, None, None] > 4) | (np.abs(mm)[None, :, None] > 4) | (np.abs(mm)[None, None, :] > 4)
assert np.abs(Pc[big]).max() < 1e-9 * np.abs(Pc).max(), np.abs(Pc[big]).max()
Pc[big] = 0
S0 = np.abs(Pc).sum(); M1 = (np.abs(Pc) * MM).sum(); M2 = (np.abs(Pc) * MM ** 2).sum()
r = np.pi / G                                       # every point is within r (sup-norm per coordinate) of a grid point
# second-order bound: P(x) >= P(g) - |grad P(g)|_1 r - M2 r^2 / 2  (Taylor along the segment; |d/dt|^2 <= (sum|m_i| r)^2)
gx = [np.fft.ifftn(Pc * 1j * mm.reshape(sh)) * G ** 3 for sh in [(G, 1, 1), (1, G, 1), (1, 1, G)]]
grad1 = sum(np.abs(g.real) for g in gx)
lower = P.real - grad1 * r - 0.5 * M2 * r ** 2 - 1e-12 * S0 * 4
ok = bool(lower.min() > 0)
hgrid = ((Nv - eta * K.NORM2) / Dv).real
out = dict(tag=tag, th=th, c=c, G=G, ok=ok, min_lower=float(lower.min()), min_P_grid=float(P.real.min()), M1=float(M1), M2=float(M2), S0=float(S0),
           h_slice_grid_max=float(hgrid.max()), D_min_grid=float(Dv.min() / K.s0), eta_rel=eta_rel, Delta_bound_if_ok=float(4 * np.arctanh(c)), secs=time.time() - t0)
print(json.dumps(out), flush=True); json.dump(out, open(f'results/slice_cert_{tag}.json', 'w'))
np.savez_compressed(f'results/slice_cert_{tag}_Pcoeffs.npz', Pc=Pc[np.ix_(*[np.r_[0:5, G - 4:G]] * 3)], c=c, th=th)
res('end')
