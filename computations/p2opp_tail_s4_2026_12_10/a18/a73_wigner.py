"""A73 Goal 1: Wigner-convention check behind the W_X sign (U(1)-false).  Tests, on the 14-dim s<=2 basis idx = (s,a,b):
 (a) rotor/dmat convention ('id' of dmat.Dj):  D^s(g^T) = D^s(g)^T exactly (UNSIGNED), and the signed variant (-1)^(a+b) D_ba fails;
 (b) fastphi.phis (the convention actually used by L_psi / G'):  phi(z^T)_{sab} = phi(z)_{sba} (unsigned);
 (c) h = diag(i,-i): phi(h z h^-1)_{sab} = (-1)^(a-b) phi(z)_{sab};  hence phi(h z^T h^-1)_{sab} = (-1)^(a+b) phi(z)_{sba};
 (d) the psi-link value q_psi = (sin psi, 0, cos psi, 0) is FIXED by z -> h z^T h^-1 (but NOT by z -> z^T, which sends psi -> pi - psi).
Algebra (proved): D(g)=exp(-i alpha n.J) with Jx, Jz real symmetric and Jy imaginary antisymmetric; g^T has axis (nx,-ny,nz), so D(g^T)=exp(-i alpha(nxJx-nyJy+nzJz))=D(g)^T.
D^j(h) = diag(e^{i pi m}) so D_ab(h g h^-1) = e^{i pi (m_a-m_b)} D_ab(g) = (-1)^(a-b) D_ab(g) (m_a-m_b = a-b in Z); (-1)^(a-b) = (-1)^(a+b)."""
import numpy as np, json, sys, os
sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'); import dmat
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FP
idx, pos = dmat.basis(2); P = np.array([pos[(s, b, a)] for s, a, b in idx]); sg = np.array([(-1.0) ** (a + b) for s, a, b in idx])
rng = np.random.default_rng(73); out = dict(calibration=FP.calibrate()[0])
def U_of(q): a, b, c, d = q; return np.array([[a + 1j * b, -c + 1j * d], [c + 1j * d, a - 1j * b]])
def q_of(U): return np.array([U[0, 0].real, U[0, 0].imag, U[1, 0].real, U[1, 0].imag])
h = np.diag([1j, -1j]); qs = rng.normal(size=(200, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]
ea_uns = ea_sgn = 0.0
for q in qs[:60]:
    g = U_of(q)
    for s in range(3):
        A = dmat.Dj(s, g.T, 'id'); B = dmat.Dj(s, g, 'id'); S = np.array([[(-1.0) ** (a + b) for b in range(s + 1)] for a in range(s + 1)])
        ea_uns = max(ea_uns, np.abs(A - B.T).max()); ea_sgn = max(ea_sgn, np.abs(A - S * B.T).max() if s > 0 else 0.0)
out['a_rotor_DgT_eq_DgTransp_maxerr'] = float(ea_uns); out['a_rotor_signed_variant_maxerr'] = float(ea_sgn)
ph = lambda Q: FP.phis(np.atleast_2d(Q))
Pz = ph(qs); PT = ph(np.array([q_of(U_of(q).T) for q in qs])); PH = ph(np.array([q_of(h @ U_of(q) @ h.conj().T) for q in qs]))
PHT = ph(np.array([q_of(h @ U_of(q).T @ h.conj().T) for q in qs]))
out['b_phi_zT_unsigned_swap_maxerr'] = float(np.abs(PT - Pz[:, P]).max()); out['b_phi_zT_signed_swap_maxerr'] = float(np.abs(PT - sg * Pz[:, P]).max())
out['c_phi_hzh_sign_maxerr'] = float(np.abs(PH - sg * Pz).max()); out['c_phi_hzTh_signed_swap_maxerr'] = float(np.abs(PHT - sg * Pz[:, P]).max())
fx = []; fT = []
for psi in np.linspace(0, np.pi, 17):
    q = np.array([np.sin(psi), 0, np.cos(psi), 0]); g = U_of(q); fx.append(np.abs(h @ g.T @ h.conj().T - g).max()); fT.append(np.abs(g.T - g).max())
    p = ph(q)[0]; fx.append(np.abs(sg * p[P] - p).max())
out['d_qpsi_fixed_by_hzTh_maxerr'] = float(max(fx)); out['d_qpsi_moved_by_zT_min'] = float(min(fT[1:-1]))
# K / M invariance: h commutes with diagonal b0, b1; class functions invariant under z -> h z^T h^-1 (tr(X^T)=tr X, tr(hXh^-1)=tr X)
b0 = np.diag(np.exp(1j * np.array([0.3, -0.3]))); b1 = np.diag(np.exp(1j * np.array([0.7, -0.7]))); z = [U_of(q) for q in qs[:4]]
f = lambda z: h @ z.T @ h.conj().T; inv = np.linalg.inv
M = lambda z, B0, B1: np.trace(z[3] @ B1 @ inv(z[0]) @ B0)
out['M_swap_check'] = float(abs(M([f(x) for x in z], b0, b1) - np.trace(f(z[3]) @ b1 @ inv(f(z[0])) @ b0).conjugate().conjugate() ) * 0 + abs(M([f(x) for x in z], b0, b1) - np.trace(z[3] @ b0 @ inv(z[0]) @ b1)))
out['casimir_link_check'] = float(max(abs(np.trace(f(z[a]) @ inv(f(z[(a + 1) % 4]))) - np.trace(z[(a + 1) % 4] @ inv(z[a]) )) for a in range(4)))
print(json.dumps(out, indent=1)); json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'a73_wigner.json'), 'w'), indent=1)
