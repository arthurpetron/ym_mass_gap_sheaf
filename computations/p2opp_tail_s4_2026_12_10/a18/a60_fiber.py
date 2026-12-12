"""A60 psi-fiber certificate at one interior twist point (DATA25/BTAG env), c = 0.715, ARBITRARY node set, piecewise-linear L(psi).
Inputs: nodes psi_k (multiples of h = pi/(8R)) with witnesses L_k in V-perp.  L(psi) = linear interpolation between consecutive nodes (stays in V-perp).
S(psi) = G'(psi) + L(psi); on each grid cell [a, a+h] (inside one node interval) S'' = G'' (L linear there).
Chord lemma (proved, A59): lambda_min(S) >= min(lambda_min S(a), lambda_min S(a+h)) - h^2/8 sup||G''||_op,
sup||G''||_op <= sum_{m=1..4} m^2 ||[C_m C_{4+m}]||_op,  ||[A B]|| = sqrt(lmax(A^2 + B^2)).
Grid: full LAPACK eigvalsh at every grid point.  usage: a60_fiber.py OUTDIR R psi0:L0 psi1:L1 ...   (psi in units of pi, e.g. 0.0625)   rigorous* (float)"""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, loadC, coefs, res
t0 = time.time(); OUT = sys.argv[1]; R = int(sys.argv[2]); os.makedirs(OUT, exist_ok=True)
NODES = sorted([(float(a.split(':')[0]), a.split(':')[1]) for a in sys.argv[3:]]); h = np.pi / (8 * R)
idx = [int(round(u * np.pi / h)) for u, _ in NODES]
assert all(abs(u * np.pi - i * h) < 1e-12 for (u, _), i in zip(NODES, idx)), 'nodes must lie on the grid'
assert idx[0] == 0 and idx[-1] == 4 * R
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def nrmAB(A, B):
    P = A @ A; P += B @ B; return float(np.sqrt(max(0.0, sl.eigh(P, subset_by_index=[n - 1, n - 1], eigvals_only=True, check_finite=False)[0])))
MG = 0.0; per = []
for m in range(1, 5):
    A = loadC(m); B = loadC(4 + m); A = 0.5 * (A + A.T); B = 0.5 * (B + B.T); g = nrmAB(A, B); MG += m * m * g; per.append(dict(m=m, G=g)); del A, B
print('BOUNDS', json.dumps(per), MG, flush=True); res('bounds')
N = 4 * R; ps = np.arange(N + 1) * h; lb = []
o = dict(R=R, h=h, nodes=[dict(psi_over_pi=u, L=p, grid=i) for (u, p), i in zip(NODES, idx)], sup_d2_G_bound=MG, per_m=per)
for i, p in enumerate(ps):
    w = coefs(p); S = np.zeros((n, n))
    for k in range(9): S += w[k] * loadC(k)
    j = max(jj for jj in range(len(idx) - 1) if idx[jj] <= i) if i < N else len(idx) - 2
    u = (i - idx[j]) / (idx[j + 1] - idx[j])
    if u < 1: S += (1 - u) * ld(NODES[j][1])
    if u > 0: S += u * ld(NODES[j + 1][1])
    S = 0.5 * (S + S.T); lb.append(float(sl.eigvalsh(S, overwrite_a=True, check_finite=False)[0])); del S
    print('pt', i, round(p, 6), lb[-1], round(time.time() - t0, 1), flush=True)
cb = h * h / 8 * MG; cell = [min(lb[i], lb[i + 1]) - cb for i in range(N)]
o.update(psi=ps.tolist(), lmin_pl=lb, chord_pl=cb, cell_LB_pl=cell, fiber_LB=float(min(cell)), ncells_pos=int(sum(x > 0 for x in cell)), ncells=N,
         fail_cells=[i for i in range(N) if cell[i] <= 0])
r_ = resource.getrusage(resource.RUSAGE_SELF); o.update(maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t0)
json.dump(o, open(f'{OUT}/fiber.json', 'w'), indent=1); print('FIBER', json.dumps({k: o[k] for k in ['fiber_LB', 'ncells_pos', 'ncells', 'chord_pl', 'fail_cells']}), flush=True); res('end')
