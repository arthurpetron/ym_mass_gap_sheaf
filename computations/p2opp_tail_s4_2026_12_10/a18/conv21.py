"""A21: convert an A3-era psi_admm dual (full 2744^2 complex64 Y, U in the original rotor basis; backchain_wt copy, read-only)
to the A18 real Z2xZ2 block format: Y, U -> Re (G(psi) is real in this basis, so Re of a certificate is a certificate), diagonal isotypic
blocks (= group twirl, also a certificate by invariance), and the constant multiplier L0 = P_perp(S), S = -rho sym(U) (S-fixed transport, as
psi_cover2 / scurve18).  Writes data18/<out>.npz with keys c, D=0, pc, psis, rho, L0_b, Y0_b, U0_b (J = 1 warm format).  NUMERIC conversion;
the certificate is verify18b.py.   usage: conv21.py src.npz out c psi"""
import numpy as np, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
src, out, c, psi = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4])
dat = Data(c); w = np.load(src); rho = float(w['rho']); o = dict(c=c, D=0, pc=psi, psis=np.array([psi]), rho=rho)
for key in ('Y', 'U'):
    Mf = w[key].real.astype(np.float64); Mf = 0.5 * (Mf + Mf.T)
    for b, Q in enumerate(dat.Qs): o[f'{key}0_{b}'] = Q.T @ Mf @ Q
    del Mf
L0 = dat.Pperp([-rho * o[f'U0_{b}'] for b in range(4)])
for b in range(4): o[f'L0_{b}'] = L0[b]
lm, er = lmin_blocks([a + l for a, l in zip(dat.Gc(psi), L0)])
print('rho', rho, 'it', int(w['it']), 'lmin at psi', psi, lm, er, flush=True)
np.savez(os.path.join(DATA, out + '.npz'), **o); res('end')
