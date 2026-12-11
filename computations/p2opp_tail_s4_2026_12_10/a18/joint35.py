"""A35 driver: joint multi-twist ADMM on the psi-independent edge t1 = 0 at twists t0 in {0, pi/4, pi/2, pi} (builds kc00, kq40, kch0, kcp0),
S = 2, c0 = 0.715, psi = pi/2 (psi-independent by Thm J), K-real basis n = 2744.  usage: joint35.py P budget_s
L(t0) = sum_{m<P} L_m cos(m t0).  Scratch (Z_j, U_j, G_j, witnesses) in /tmp/ym35 (separate disk); nothing binary is committed.
Init: least-squares fit of the per-twist witnesses (L31_c00, 1/2(L31_c00 + L33_ch0) at pi/4 [A34 best], L33_ch0, L33_cp0) to the cos basis."""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
import common25 as c25
from common25 import n, dd, rotor_parts, kreal, res
from joint35core import Joint
P, budget = int(sys.argv[1]), float(sys.argv[2]); OTAG = os.environ.get('OTAG', '')
TW = [('kc00', 'data27/kc00', 0.0), ('kq40', 'data34/kq40', np.pi / 4), ('kch0', 'data27/kch0', np.pi / 2), ('kcp0', 'data27/kcp0', np.pi)]
SCR = '/tmp/ym35'; os.makedirs(f'{SCR}/p{P}', exist_ok=True); psi = np.pi / 2
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
class FS:
    def path(s, k): return f'{SCR}/{k}.bin' if k.startswith('G') else f'{SCR}/p{P}/{k}.bin'
    def get(s, k): return np.fromfile(s.path(k), dtype=np.float64).reshape(n, n)
    def put(s, k, v): np.ascontiguousarray(v, dtype=np.float64).tofile(s.path(k))
st = FS(); t00 = time.time(); out = dict(P=P, twists=[t for _, _, t in TW], builds=[b for b, _, _ in TW], psi=psi, c0=0.715, n=n)
for j, (b, d, t) in enumerate(TW):
    if not os.path.exists(st.path(f'G{j}')):
        c25.DATA25 = os.path.join(HERE, d); G = c25.Gp(psi); st.put(f'G{j}', 0.5 * (G + G.T)); del G
res('G built')
Phi = np.array([[np.cos(m * t) for m in range(P)] for _, _, t in TW]); out['Phi'] = Phi.tolist()
def wit(j):
    f = {0: ['data27/kc00/L31_c00_M0.bin'], 1: ['data27/kc00/L31_c00_M0.bin', 'data27/kch0/L33_ch0_M0.bin'], 2: ['data27/kch0/L33_ch0_M0.bin'], 3: ['data27/kcp0/L33_cp0_M0.bin']}[j]
    A = sum(np.fromfile(os.path.join(HERE, x)).reshape(n, n) for x in f) / len(f); return A
C = np.linalg.inv(Phi.T @ Phi) @ Phi.T; Lfit = []
for m in range(P):
    A = None
    for j in range(4):
        A = C[m, j] * wit(j) if A is None else A + C[m, j] * wit(j)
    X = A - PVk(A); Lfit.append(0.5 * (X + X.T)); del A, X
jt = Joint(st, PVk, Phi, n, alpha=float(os.environ.get('ALPHA', '1.7')), log=lambda r: print('check', json.dumps({k: v for k, v in r.items()}), flush=True))
rho0 = float(os.environ.get('RHO0', '0.015')); WARM = os.environ.get('WARM', '')
if WARM:   # warm start from a finished lower-p run: copy its (Z_j, U_j, rho); the p-term LS extraction then starts from (at least) its fit
    import shutil; del Lfit
    for j in range(4):
        for k in ('Z', 'U'): shutil.copyfile(f'{SCR}/p{WARM}/{k}{j}.bin', f'{SCR}/p{P}/{k}{j}.bin')
    jt.rho = float(os.environ['WARM_RHO']); pl, pls = jt.primal(); out['warm'] = dict(from_p=WARM, rho=jt.rho, init_primal_by_twist=pls); out['init_lmin_by_twist'] = pls
else:
    out['init_lmin_by_twist'] = jt.init(Lfit, rho0); del Lfit
print('init lmin(G_j + Lfit(t_j))', out['init_lmin_by_twist'], flush=True); res('init')
R = jt.run(budget - (time.time() - t00), every=int(os.environ.get('EVERY', '4')), rhomin=5e-4, rhomax=float(os.environ.get('RHOMAX', '0.025')))
out.update(R); json.dump(out, open(os.path.join(HERE, f'joint35_p{P}{OTAG}.json'), 'w'), indent=1)
o = jt.recheck(R['best_dual']['delta']); out['recheck'] = o
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, total_wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'joint35_p{P}{OTAG}.json'), 'w'), indent=1); print('RECHECK', json.dumps(o)); res('end')
