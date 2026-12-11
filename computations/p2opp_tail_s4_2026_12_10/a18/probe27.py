"""A27 corner probe (NUMERIC): bottom eigenpairs of G'(psi) (and G' + Lend_r1) at a K-real data set; psi-overlap of bottom eigenvectors.
Interlacing note: G(c) = G(0.715) + (c - 0.715) P_V X0 X0^* P_V is a rank-<=2 (K-real) PSD update, so lambda_min(G(c) + L) <= lambda_3(G(0.715) + L) for every c.
usage: probe27.py DATADIR BTAG"""
import numpy as np, sys, os, json, resource
import scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ['DATA25'] = sys.argv[1]; os.environ['BTAG'] = sys.argv[2]
from common25 import *
L = np.fromfile(os.path.join(HERE, 'data25/kr1/Lend_r1.bin'), dtype=np.float64).reshape(n, n)
out = dict(dir=sys.argv[1], rows=[]); V0 = None
for p in (0.0, 0.8, 1.5707963267948966):
    G = Gp(p); ev, V = sl.eigh(G, subset_by_index=[0, 7], driver='evr', check_finite=False); G += L; evL = sl.eigh(G, eigvals_only=True, subset_by_index=[0, 7], driver='evr', check_finite=False); del G
    row = dict(psi=p, G_bottom8=ev.tolist(), GL_bottom8=evL.tolist())
    if V0 is None: V0 = V[:, :4]
    else: row['overlap_bottom4_with_psi0'] = np.linalg.svd(V0.T @ V[:, :4], compute_uv=False).tolist()
    out['rows'].append(row); print(row, flush=True)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
json.dump(out, open(os.path.join(HERE, 'probe27_' + sys.argv[2] + '.json'), 'w'), indent=1)
