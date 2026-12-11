"""A22: consistent multi-point warm start for a joint window: Y_j from the nearest source state (by psi; sources are J-point npz files with
Y{j}_b and psis), U_j = -(C_j + Lc)/rho where Lc is a fitted constant multiplier (combo22 output), so that the initial certificate estimate
equals the fitted combination (no restart transient from mismatched U).  usage: warm22.py c psi_lo psi_hi J rho Lc_name out src1 [src2 ...]"""
import numpy as np, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
c, plo, phi, J, rho, lcn, out = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), sys.argv[6], sys.argv[7]
srcs = sys.argv[8:]; dat = Data(c); psis = np.linspace(plo, phi, J)
wl = np.load(os.path.join(DATA, lcn + '.npz')); Lc = [wl[f'L0_{b}'] for b in range(4)]; del wl
cat = []
for s in srcs:
    w = np.load(os.path.join(DATA, s + '.npz'))
    for j, p in enumerate(np.atleast_1d(w['psis'])): cat.append((float(p), s, j))
o = dict(rho=rho, psis=psis, c=c, D=0, pc=0.5 * (plo + phi))
for j, p in enumerate(psis):
    _, s, js = min(cat, key=lambda t: abs(t[0] - p)); w = np.load(os.path.join(DATA, s + '.npz')); Cj = dat.Gc(p)
    for b in range(4): o[f'Y{j}_{b}'] = w[f'Y{js}_{b}']; o[f'U{j}_{b}'] = -(Cj[b] + Lc[b]) / rho
    print(j, p, 'Y from', s, js, flush=True); del w
for b in range(4): o[f'L0_{b}'] = Lc[b]
np.savez(os.path.join(DATA, out + '.npz'), **o); res('end')
