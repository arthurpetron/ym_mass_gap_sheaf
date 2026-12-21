"""A165 (a165_pack_A.py): form A = sym(G) + sym(L), verify lmin by eigvalsh, save upper triangle (30.1 MiB) to OUTA. U(1)-false."""
import numpy as np, scipy.linalg as sl, os, json, math, time, resource
n = 2744; t0 = time.time()
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
G = ld(os.environ['GPATH']); L = ld(os.environ['LPATH'])
A = 0.5 * (G + G.T) + 0.5 * (L + L.T); del G, L
lmin = float(sl.eigh(A, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0])
idx = np.triu_indices(n)
np.ascontiguousarray(A[idx], dtype=np.float64).tofile(os.environ['OUTA'])
meta = dict(corner=os.environ['CORNER'], J=int(os.environ['J']), psi=math.pi/2 + int(os.environ['J'])*math.pi/32.0,
            lmin=lmin, wall_s=time.time()-t0, maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
json.dump(meta, open(os.environ['OUTM'], 'w'), indent=1)
print("PACK", json.dumps(meta), flush=True)
