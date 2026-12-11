"""A37 driver (copy of joint36.py; output joint37_p<P>.json): RESUME the joint multi-twist ADMM (joint35core.Joint) on the psi-independent edge t1 = 0, t0 in {0, pi/4, pi/2, pi},
S = 2, c0 = 0.715, psi = pi/2 (psi-independent by Thm J), K-real basis n = 2744.   usage: joint36.py P budget_s
  RESUME_FROM=2 RESUME_RHO=0.025 : continue from the (Z_j, U_j) state left in /tmp/ym35/p<RESUME_FROM> (P == RESUME_FROM: in place;
  P > RESUME_FROM: copy Z_j, U_j into /tmp/ym35/p<P>; the extra cos(m t0) coefficients start from the LS extraction, i.e. L_2 = 0 in spirit).
L(t0) = sum_{m<P} L_m cos(m t0).  G_j already in /tmp/ym35/G<j>.bin (built in A35).  Nothing binary is committed."""
import numpy as np, sys, os, json, time, resource, shutil
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
import common25 as c25
from common25 import n, dd, rotor_parts, kreal, res
from joint35core import Joint
P, budget = int(sys.argv[1]), float(sys.argv[2]); OTAG = os.environ.get('OTAG', '')
TW = [0.0, np.pi / 4, np.pi / 2, np.pi]; SCR = '/tmp/ym35'; os.makedirs(f'{SCR}/p{P}', exist_ok=True); psi = np.pi / 2
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
class FS:
    def path(s, k): return f'{SCR}/{k}.bin' if k.startswith('G') else f'{SCR}/p{P}/{k}.bin'
    def get(s, k): return np.fromfile(s.path(k), dtype=np.float64).reshape(n, n)
    def put(s, k, v): np.ascontiguousarray(v, dtype=np.float64).tofile(s.path(k))
st = FS(); t00 = time.time(); out = dict(P=P, twists=TW, builds=['kc00', 'kq40', 'kch0', 'kcp0'], psi=psi, c0=0.715, n=n)
for j in range(4): assert os.path.exists(st.path(f'G{j}')), 'G missing'
Phi = np.array([[np.cos(m * t) for m in range(P)] for t in TW]); out['Phi'] = Phi.tolist()
jt = Joint(st, PVk, Phi, n, alpha=float(os.environ.get('ALPHA', '1.7')), log=lambda r: print('check', json.dumps(r), flush=True))
RF = int(os.environ['RESUME_FROM'])
if RF != P:
    for j in range(4):
        for k in ('Z', 'U'): shutil.copyfile(f'{SCR}/p{RF}/{k}{j}.bin', f'{SCR}/p{P}/{k}{j}.bin')
jt.rho = float(os.environ['RESUME_RHO']); pl, pls = jt.primal(); out['resume'] = dict(from_p=RF, rho=jt.rho, init_primal_by_twist=pls)
print('resume lmin(G_j + L(t_j))', pls, flush=True); res('init')
R = jt.run(budget - (time.time() - t00), every=int(os.environ.get('EVERY', '4')), rhomin=5e-4, rhomax=float(os.environ.get('RHOMAX', '0.025')))
out.update(R); json.dump(out, open(os.path.join(HERE, f'joint37_p{P}{OTAG}.json'), 'w'), indent=1)
o = jt.recheck(R['best_dual']['delta']); out['recheck'] = o
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, total_wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'joint37_p{P}{OTAG}.json'), 'w'), indent=1); print('RECHECK', json.dumps(o)); res('end')
