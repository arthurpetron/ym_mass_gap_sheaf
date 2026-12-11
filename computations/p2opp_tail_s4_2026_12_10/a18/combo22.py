"""A22 item 1: convex combinations of existing constant multipliers on a bridging window (NUMERIC search; certificate via verify18b on the
saved combination).  lambda_min(P_V G_c(psi) + sum_k t_k L_k) is concave in t, so min over a psi grid is concave: grid search over t.
usage: combo22.py c psi_lo psi_hi npts out name1 name2 [name3]"""
import numpy as np, sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common18 import *
c, plo, phi, npts, out = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]; names = sys.argv[6:]
dat = Data(c); Ls = []
for nm in names:
    w = np.load(os.path.join(DATA, nm + '.npz')); assert int(w['D']) == 0; Ls.append([w[f'L0_{b}'] for b in range(4)]); del w
grid = np.linspace(plo, phi, npts); G = [dat.Gc(p) for p in grid]; res('load')
def lmins(t): return [lmin_blocks([G[i][b] + sum(tk * L[b] for tk, L in zip(t, Ls)) for b in range(4)])[0] for i in range(len(grid))]
K = len(Ls); step = 0.1; best = None; rows = []
cands = [t for t in itertools.product(np.arange(0, 1 + 1e-9, step), repeat=K - 1) if sum(t) <= 1 + 1e-9]
for t0 in cands:
    t = list(t0) + [1 - sum(t0)]; lm = lmins(t); m = min(lm); rows.append(dict(t=t, min=m)); print(t, m, flush=True)
    if best is None or m > best[1]: best = (t, m, lm)
# local refine around best (step 0.02)
t_b = best[0]
for _ in range(2):
    for dlt in itertools.product([-0.02, 0, 0.02], repeat=K - 1):
        t0 = [min(max(t_b[k] + dlt[k], 0), 1) for k in range(K - 1)]
        if sum(t0) > 1: continue
        t = t0 + [1 - sum(t0)]; lm = lmins(t); m = min(lm)
        if m > best[1]: best = (t, m, lm)
    t_b = best[0]
print('BEST', best[0], best[1], flush=True)
Lc = [sum(tk * L[b] for tk, L in zip(best[0], Ls)) for b in range(4)]
np.savez(os.path.join(DATA, out + '.npz'), c=c, D=0, pc=0.5 * (plo + phi), psis=grid, rho=0.0, **{f'L0_{b}': Lc[b] for b in range(4)})
json.dump(dict(c=c, window=[plo, phi], names=names, best_t=best[0], best_min=best[1], per_psi=dict(zip([float(x) for x in grid], best[2])), coarse=rows),
          open(os.path.join(HERE, f'combo22_{out}.json'), 'w'), indent=1); res('end')
