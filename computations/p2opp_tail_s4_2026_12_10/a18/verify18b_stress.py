"""A18 independent recheck of a verify18.py certificate (rigorous*, float, no directed rounding), with extra allowances:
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
Lam = (LamG + LamL) * float(os.environ.get("LAMF","1.000001"))
delta = sum(c * a + b for a, b in zip(lk['off0'], lk['off1'])); recon = 1e-14 * sum(nk)
allow = rv + delta + recon; print('Lam', Lam, 'rv', rv, 'delta', delta, 'recon', recon, flush=True)
def F(p):
    out = dat.Gc(p)
    for r in range(R):
        fr = float(fs[r](p))
        for b in range(4): out[b] += fr * Ls[r][b]
    return out
pts = []; ps = plo; covered = plo; ok = True; first = True
while True:
    ps = min(ps, phi); lm, er = lmin_blocks(F(ps)); r = (lm - 10 * er - allow) / Lam
    pts.append(dict(psi=ps, lmin=lm, radius=r))
    if r <= 0 or ps - r > covered: ok = False; print('FAIL at', pts[-1], 'covered', covered, flush=True); break
    covered = ps + r
    if covered >= phi: break
    ps = ps + float(os.environ.get("STEP","1.5")) * r
    if len(pts) % 50 == 0: print(pts[-1], covered, flush=True)
out = dict(name=name, c=c, D=D, Lam=Lam, rv=rv, delta=delta, recon=recon, n_eval=len(pts), certified_to=float(min(covered, phi)) if ok else float(covered),
           complete=bool(ok), lmin_min=min(p['lmin'] for p in pts), min_radius=min(p['radius'] for p in pts))
json.dump(out, open(os.path.join(HERE, f'verify18b_stress_{name}.json'), 'w'), indent=1)
print('RECHECK', name, 'complete', ok, 'covered', covered, 'evals', len(pts), flush=True); res('end')
