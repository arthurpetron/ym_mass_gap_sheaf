"""S-fixed baseline (NUMERIC, each value rigorous*-style float eig): lambda_min(P_V G_c(psi) + L0) with L0 = P_perp(S(0)), S(0) = -rho U from a
psi = 0 dual (default: ex9149 checkpoint, c = 0.9149), at a list of psi.  This is the true (not Lipschitz-bounded) reach of a single-point
dual transported with D = 0 (no re-optimisation).  Usage: scurve18.py c warm.npz psi1,psi2,... [out.json]"""
import numpy as np, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
c = float(sys.argv[1]); w = np.load(sys.argv[2]); ps = [float(x) for x in sys.argv[3].split(',')]; out = sys.argv[4] if len(sys.argv) > 4 else None
dat = Data(c); rho = float(w['rho'])
if 'L0_0' in w.files: L0 = [w[f'L0_{b}'] for b in range(4)]
else: L0 = dat.Pperp([-rho * 0.5 * (w[f'U{b}'] + w[f'U{b}'].T) for b in range(4)])
rows = []
for p in ps:
    F = [a + b for a, b in zip(dat.Gc(p), L0)]; lm, er = lmin_blocks(F); rows.append(dict(psi=p, lmin=lm, eig_err=er)); print(rows[-1], flush=True)
if out: json.dump(dict(c=c, warm=sys.argv[2], rows=rows), open(out, 'w'), indent=1)
res('end')
