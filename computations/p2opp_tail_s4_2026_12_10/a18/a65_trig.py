"""A65 Goal 2: trig-polynomial psi-interpolation of certified V-perp witnesses (c = 0.715, one interior twist point via DATA25/BTAG).
G'(psi) = C_0 + sum_{m=1..4} (cos(m psi) C_m + sin(m psi) C_{4+m}) (common25.coefs).  Nodes psi_j with witnesses L_j (P_V L_j = 0).
L_trig(psi) = sum_j a_j(psi) L_j with a_j in a trig space spanned by a subset of coefs, a_j(psi_i) = delta_ij  =>  L_trig(psi_j) = L_j (node certificates unchanged)
and P_V L_trig(psi) = sum_j a_j(psi) P_V L_j (P_V is psi-independent), so ||P_V L_trig(psi)||_F <= sum_j |a_j(psi)| max_j ||P_V L_j||_F.
Variants: trig2 = span{1, cos 2psi, sin 2psi, cos 4psi, sin 4psi} (exactly 5 nodes); minD2 = full 9-dim span, weighted min-norm (weights m^4, 1e-6 at m = 0) interpolation.
S(psi) = G'(psi) + L_trig(psi) is again in span(coefs) with coefficient matrices S_k = C_k + sum_j beta_kj L_j, so the A59 chord lemma applies verbatim:
lambda_min(S) >= min(lambda_min S(a), lambda_min S(a+h)) - h^2/8 sup||S''||,  sup||S''|| <= sum_m m^2 ||[S_m S_{4+m}]||_op.   rigorous* (float)
usage: a65_trig.py OUTDIR R VARIANT psi0:L0 psi1:L1 ...  (psi in units of pi)"""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, loadC, coefs, res
t0 = time.time(); OUT = sys.argv[1]; R = int(sys.argv[2]); VAR = sys.argv[3]; os.makedirs(OUT, exist_ok=True)
NODES = sorted([(float(a.split(':')[0]) * np.pi, a.split(':')[1]) for a in sys.argv[4:]]); J = len(NODES); h = np.pi / (8 * R)
Vm = np.array([coefs(p) for p, _ in NODES])                      # J x 9
if VAR == 'trig2':
    ks = [0, 2, 4, 6, 8]; assert J == 5
    B = np.zeros((9, J)); B[ks, :] = np.linalg.inv(Vm[:, ks])      # coefficient k of a_j
elif VAR == 'minD2':
    w = np.array([1e-6] + [m ** 4 for m in range(1, 5)] * 2, float); Wi = np.diag(1 / w)
    B = Wi @ Vm.T @ np.linalg.inv(Vm @ Wi @ Vm.T)
else: raise SystemExit('variant')
interp_err = float(np.abs(Vm @ B - np.eye(J)).max())
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A).tofile(p)
for k in range(9):
    A = loadC(k); A = 0.5 * (A + A.T)
    for j in range(J):
        if B[k, j] != 0: A += B[k, j] * ld(NODES[j][1])
    sv(f'{OUT}/S{k}.bin', 0.5 * (A + A.T)); del A
def nrmAB(A, Bm):
    P = A @ A; P += Bm @ Bm; return float(np.sqrt(max(0.0, sl.eigh(P, subset_by_index=[n - 1, n - 1], eigvals_only=True, check_finite=False)[0])))
MS = 0.0; per = []
for m in range(1, 5):
    g = nrmAB(ld(f'{OUT}/S{m}.bin'), ld(f'{OUT}/S{4 + m}.bin')); MS += m * m * g; per.append(dict(m=m, S=g))
print('BOUNDS', VAR, json.dumps(per), MS, flush=True); res('bounds')
N = 4 * R; ps = np.arange(N + 1) * h; lb = []; asum = []
for i, p in enumerate(ps):
    c = coefs(p); S = np.zeros((n, n))
    for k in range(9): S += c[k] * ld(f'{OUT}/S{k}.bin')
    asum.append(float(np.abs(np.array(c) @ B).sum()))
    lb.append(float(sl.eigvalsh(S, overwrite_a=True, check_finite=False)[0])); del S
    print('pt', i, round(p, 6), lb[-1], round(asum[-1], 3), round(time.time() - t0, 1), flush=True)
for k in range(9): os.remove(f'{OUT}/S{k}.bin')
cb = h * h / 8 * MS; cell = [min(lb[i], lb[i + 1]) - cb for i in range(N)]
mlb = min(lb); Rneed = int(np.ceil(np.pi / 8 * np.sqrt(MS / 8 / mlb))) if mlb > 0 else None
o = dict(variant=VAR, R=R, h=h, nodes=[dict(psi_over_pi=p / np.pi, L=f) for p, f in NODES], beta=B.tolist(), interp_err=interp_err, sup_d2_S_bound=MS, per_m=per,
         psi=ps.tolist(), lmin_trig=lb, sum_abs_a=asum, max_sum_abs_a=max(asum), chord=cb, cell_LB=cell, fiber_LB=float(min(cell)), ncells_pos=int(sum(x > 0 for x in cell)), ncells=N,
         min_grid_lmin=mlb, R_needed_for_chord_below_min_grid=Rneed)
r_ = resource.getrusage(resource.RUSAGE_SELF); o.update(maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t0)
json.dump(o, open(f'{OUT}/trig.json', 'w'), indent=1)
print('TRIG', json.dumps({k: o[k] for k in ['variant', 'sup_d2_S_bound', 'fiber_LB', 'ncells_pos', 'ncells', 'chord', 'min_grid_lmin', 'max_sum_abs_a', 'interp_err', 'R_needed_for_chord_below_min_grid']}), flush=True); res('end')
