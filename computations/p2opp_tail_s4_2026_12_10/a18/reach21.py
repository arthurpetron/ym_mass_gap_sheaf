"""A21 reach21.py: two-sided reach of a constant multiplier from psi_k = plo (upward to phi, downward to psi_lo2 = argv[4]); same allowances as verify18b (Lam*(1+1e-6)*LAMF, eig_err x10, leakage delta, recon, step 1.5r). Built from verify18b.py.
Original doc: A18 independent recheck of a verify18.py certificate (rigorous*, float, no directed rounding), with extra allowances:
  * Lam inflated by (1 + 1e-6) (float error of the op-norm eigenvalues), eig_err x 10;
  * delta = sum_k (c ||O0_k||_F + ||O1_k||_F) from leak18.json: the off-block part of P_V G_c dropped by the Z2xZ2 blocks;
  * recon allowance 1e-14 * sum_k ||PG_k||_op (degree-4 reconstruction error 2.3e-15 relative, build18.json);
  * step 1.5 r instead of 1.9 r (more overlap).  Same Weyl/Lipschitz logic as verify18.py.  usage: verify18b.py name psi_lo psi_hi"""
import numpy as np, sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
name, plo, phi = sys.argv[1], float(sys.argv[2]), float(sys.argv[3])
w = np.load(os.path.join(DATA, name + '.npz')); c = float(w['c']); D = int(w['D']); pc = float(w['pc'])
fs, dfs = fbasis(D, pc); R = len(fs); Ls = [[w[f'L{r}_{b}'] for b in range(4)] for r in range(R)]; del w
dat = Data(c); lk = json.load(open(os.path.join(HERE, 'leak18.json')))
def opn(Bl): return max(float(np.abs(np.linalg.eigvalsh(0.5 * (B + B.T))).max()) for B in Bl)
nk = [opn(dat.PG[k]) for k in range(9)]
LamG = sum(m * (nk[m] + nk[4 + m]) for m in range(1, 5))
grid = np.linspace(plo, phi, 4001)
LamL = sum(float(np.abs(dfs[r](grid)).max()) * 1.001 * opn(Ls[r]) for r in range(R))
rv = 0.0
for r in range(R):
    P = dat.PV(Ls[r]); rv += float(np.abs(fs[r](grid)).max()) * 1.001 * float(np.sqrt(sum(np.linalg.norm(B) ** 2 for B in P))); del P
Lam = (LamG + LamL) * (1 + 1e-6)
delta = sum(c * a + b for a, b in zip(lk['off0'], lk['off1'])); recon = 1e-14 * sum(nk)
allow = rv + delta + recon; print('Lam', Lam, 'rv', rv, 'delta', delta, 'recon', recon, flush=True)
def F(p):
    out = dat.Gc(p)
    for r in range(R):
        fr = float(fs[r](p))
        for b in range(4): out[b] += fr * Ls[r][b]
    return out
LAMF = float(os.environ.get('LAMF', '1.0')); Lam = Lam * LAMF
plo2 = float(sys.argv[4])
def walk(start, stop, sgn):
    ps = start; covered = start; n_ev = 0
    while True:
        lm, er = lmin_blocks(F(ps)); n_ev += 1; r = (lm - 10 * er - allow) / Lam
        if r <= 0 or sgn * (covered - ps) + r < 0: return covered, n_ev, False
        covered = ps + sgn * r
        if sgn * (covered - stop) >= 0: return stop, n_ev, True
        ps = ps + sgn * 1.5 * r
up, nu, okU = walk(plo, phi, 1); dn, nd, okD = walk(plo, plo2, -1)
out = dict(name=name, psik=plo, LAMF=LAMF, Lam=Lam, delta=delta, up=up, up_complete=okU, down=dn, down_complete=okD, n_eval=nu + nd)
json.dump(out, open(os.path.join(HERE, f'reach21_{name}_L{LAMF}.json'), 'w'), indent=1); print('REACH', out, flush=True); res('end')
