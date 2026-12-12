"""A59 (A58 recheck with psi from env PSI) independent recheck of a saved witness L (K-real, n x n float64): old A57 P_V route (common25.PV_fro via dd.PVfull + rotor_parts),
symmetry, full LAPACK eigvalsh of G'(pi/2) + L.  usage: a58_recheck.py L.bin OUT.json   (rigorous* (float))"""
import numpy as np, scipy.linalg as sl, sys, json, resource
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from common25 import n, Gp, PV_fro, res
L = np.fromfile(sys.argv[1], dtype=np.float64).reshape(n, n); psi = float(__import__('os').environ.get('PSI', repr(np.pi / 2))); G = Gp(psi); G = 0.5 * (G + G.T)
o = dict(psi=psi, L=sys.argv[1], L_sym=float(np.abs(L - L.T).max()), L_fro=float(np.linalg.norm(L)), PV_L_fro_oldroute=PV_fro(L), G_fro=float(np.linalg.norm(G)))
e = sl.eigvalsh(G + L, check_finite=False); o.update(lmin=float(e[0]), low5=[float(x) for x in e[:5]], lmax=float(e[-1]))
# float error allowance: |delta lambda| <= ~ n * eps * ||G+L||_2 (backward-stable symmetric eigensolver)
o['eig_err_bound'] = float(n * np.finfo(float).eps * max(abs(e[0]), abs(e[-1]))); o['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
json.dump(o, open(sys.argv[2], 'w'), indent=1); print(json.dumps(o)); res('end')
