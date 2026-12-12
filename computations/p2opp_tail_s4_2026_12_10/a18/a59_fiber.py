"""A59 psi-fiber certificate at one interior twist point (DATA25/BTAG env), c = 0.715.
Inputs: 5 witnesses L_k in V-perp at psi_k = k pi/8 (k = 0..4).  Two interpolants, both identically in V-perp (V-perp is linear):
 (a) trig:  L(psi) = sum_j Lam_j b_j(psi), b = [1, cos2psi, sin2psi, cos4psi, sin4psi], interpolating the 5 nodes;
 (b) p.l.:  L(psi) piecewise linear between consecutive nodes.
S(psi) = G'(psi) + L(psi);  G'(psi) = C0 + sum_m C_m cos m psi + C_{4+m} sin m psi (exact, m <= 4).
Chord lemma (proved): on [a, b], h = b - a, lambda_min(S(psi)) >= min(lambda_min S(a), lambda_min S(b)) - h^2/8 sup ||S''||_op
 (Weyl + concavity of lambda_min + Taylor integral remainder).  sup||S''|| <= sum_m m^2 ||[A_m B_m]||_op, ||[A B]|| = sqrt(lmax(A^2 + B^2)) (A, B sym).
 (a): S'' coefficients from C and Lam;  (b): S'' = G'' on each coarse interval (L linear there).
Dense grid psi_i = i pi/(8 R), i = 0..4R: full eigvalsh.  usage: a59_fiber.py OUTDIR R L0 L1 L2 L3 L4   (rigorous* (float))"""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, loadC, coefs, res
t0 = time.time(); OUT = sys.argv[1]; R = int(sys.argv[2]); LP = sys.argv[3:8]; os.makedirs(OUT, exist_ok=True)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def bas(p): return np.array([1.0, np.cos(2 * p), np.sin(2 * p), np.cos(4 * p), np.sin(4 * p)])
nodes = np.arange(5) * np.pi / 8; Mb = np.array([bas(p) for p in nodes]); Minv = np.linalg.inv(Mb); o = dict(R=R, L=LP, cond_interp=float(np.linalg.cond(Mb)))
for j in range(5):
    A = np.zeros((n, n))
    for k in range(5):
        Lk = ld(LP[k]); A += Minv[j, k] * (0.5 * (Lk + Lk.T)); del Lk
    sv(f'{OUT}/Lam{j}.bin', A); o[f'Lam{j}_fro'] = float(np.linalg.norm(A)); del A
def nrmAB(A, B):
    P = A @ A; P += B @ B; return float(np.sqrt(max(0.0, sl.eigh(P, subset_by_index=[n - 1, n - 1], eigvals_only=True, check_finite=False)[0])))
lamidx = {2: (1, 2), 4: (3, 4)}; MG = 0.0; MS = 0.0; per = []
for m in range(1, 5):
    A = loadC(m); B = loadC(4 + m); A = 0.5 * (A + A.T); B = 0.5 * (B + B.T); g = nrmAB(A, B); MG += m * m * g
    if m in lamidx:
        A += ld(f'{OUT}/Lam{lamidx[m][0]}.bin'); B += ld(f'{OUT}/Lam{lamidx[m][1]}.bin')
    s_ = nrmAB(A, B); MS += m * m * s_; per.append(dict(m=m, G=g, S=s_)); del A, B
o.update(sup_d2_G_bound=MG, sup_d2_S_trig_bound=MS, per_m=per); print('BOUNDS', json.dumps(per), MG, MS, flush=True); res('bounds')
N = 4 * R; ps = np.arange(N + 1) * np.pi / (8 * R); la = []; lb = []
for i, p in enumerate(ps):
    w = coefs(p); G = np.zeros((n, n))
    for k in range(9): G += w[k] * loadC(k)
    G = 0.5 * (G + G.T); b = bas(p); S = G.copy()
    for j in range(5): S += b[j] * ld(f'{OUT}/Lam{j}.bin')
    la.append(float(sl.eigvalsh(S, overwrite_a=True, check_finite=False)[0])); del S
    k = min(i // R, 3); u = (p - nodes[k]) / (np.pi / 8); S = G; del G
    S += (1 - u) * ld(LP[k]); S += u * ld(LP[k + 1]); S = 0.5 * (S + S.T)
    lb.append(float(sl.eigvalsh(S, overwrite_a=True, check_finite=False)[0])); del S
    print('pt', i, round(p, 6), la[-1], lb[-1], round(time.time() - t0, 1), flush=True)
h = np.pi / (8 * R); ca = h * h / 8 * MS; cb = h * h / 8 * MG
cellA = [min(la[i], la[i + 1]) - ca for i in range(N)]; cellB = [min(lb[i], lb[i + 1]) - cb for i in range(N)]
o.update(psi=ps.tolist(), lmin_trig=la, lmin_pl=lb, h=h, chord_trig=ca, chord_pl=cb, cell_LB_trig=cellA, cell_LB_pl=cellB,
         fiber_LB_trig=float(min(cellA)), fiber_LB_pl=float(min(cellB)), fiber_LB_best=float(min(max(a, b) for a, b in zip(cellA, cellB))),
         ncells_pos_trig=int(sum(x > 0 for x in cellA)), ncells_pos_pl=int(sum(x > 0 for x in cellB)), ncells_pos_best=int(sum(max(a, b) > 0 for a, b in zip(cellA, cellB))), ncells=N)
r_ = resource.getrusage(resource.RUSAGE_SELF); o.update(maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t0)
json.dump(o, open(f'{OUT}/fiber.json', 'w'), indent=1); print('FIBER', json.dumps({k: o[k] for k in ['fiber_LB_trig', 'fiber_LB_pl', 'fiber_LB_best', 'ncells_pos_best', 'ncells', 'chord_trig', 'chord_pl']}), flush=True); res('end')
