"""PLAN 2026-12-01, test T-IF1: Migdal-Kadanoff (d=4, b=2) flow of the plaquette weight from the heat-kernel point, SU(2) vs
matched U(1).  NUMERIC HEURISTIC ONLY (MK is an uncontrolled approximation; Tomboulis's rigorous use needs upper/lower MK
sandwiches).  Purpose: locate the U(1)-false content (curvature of S^3 vs flat circle) and count steps to strong coupling.
Step: bond moving f <- f^(b^(d-2)) = f^4 pointwise, then decimation a_s <- a_s^(b^2) = a_s^4 (normalised character coeffs).
SU(2): f(psi) = sum_s (s+1) a_s chi_s(psi), chi_s = sin((s+1)psi)/sin(psi), Haar (2/pi) sin^2 psi dpsi, a_s = <f,chi_s>/((s+1)<f,1>).
U(1):  f(phi) = sum_n a_n e^{i n phi}, a_n = <f,e^{in}>/<f,1>.  Start: SU(2) a_s = w^{s(s+2)}, w = 0.779; U(1) a_n = q^{n^2}, q = w^3."""
import numpy as np
w = 0.779; q = w ** 3; S = 60
psi = (np.arange(20000) + 0.5) * np.pi / 20000; hw = (2 / np.pi) * np.sin(psi) ** 2 * (np.pi / 20000)
chi = np.array([np.sin((s + 1) * psi) / np.sin(psi) for s in range(S + 1)])
phi = (np.arange(20000) + 0.5) * 2 * np.pi / 20000 - np.pi; uw = np.full(20000, 1 / 20000); N = np.arange(-S, S + 1)
E = np.cos(np.outer(N, phi))
def su2_f(a): return ((np.arange(S + 1) + 1)[:, None] * a[:, None] * chi).sum(0)
def su2_a(f): c = (chi * f * hw).sum(1); return c / ((np.arange(S + 1) + 1) * c[0])
def u1_f(a): return (a[:, None] * E).sum(0)
def u1_a(f): c = (E * f * uw).sum(1); return c / c[S]
a2 = np.array([w ** (s * (s + 2)) for s in range(S + 1)]); a1 = np.array([q ** (n * n) for n in N], float)
print('step | SU(2): a_1(spin1/2) w_eff=a_1^(1/3) min f/max f | U(1): a_1 q_eff min f/max f')
for k in range(9):
    f2 = su2_f(a2); f1 = u1_f(a1)
    print(f'{k:3d}  | {a2[1]:.5f} {a2[1]**(1/3):.4f} {f2.min()/f2.max():.3e} | {a1[S+1]:.5f} {f1.min()/f1.max():.3e}')
    f2 = np.maximum(f2, 0) ** 4; a2 = np.maximum(su2_a(f2), 0) ** 4
    f1 = np.maximum(f1, 0) ** 4; a1 = np.sign(u1_a(f1)) * np.abs(u1_a(f1)) ** 4
