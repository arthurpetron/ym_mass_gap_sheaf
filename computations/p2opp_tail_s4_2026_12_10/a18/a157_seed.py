"""A156 (a157_seed.py): affine seed search for a corner witness in V_perp (A156 option A).  U(1)-false.
V_perp is a linear subspace, so every affine combination L = A + a (B - A) + b (C - A) of stored witnesses A, B, C is again in V_perp (no projection needed; checked: ||P_V L||_F reported).
For the target corner matrix G (env GPATH) evaluate the exact bottom eigenvalue lmin(G + (L + L^T)/2) (LAPACK eigh, subset [0, 0]; rigorous* float64 as a110_node's re-check)
on a coarse (a, b) grid, then refine around the best point by successive halving; the best L is written to env OUT as the warm start for a110_node.py.
Env: GPATH, WA, WB, WC (paths; WC optional), AGRID, BGRID (comma lists), OUT, OUTJ.  Typical use: A = edge witness at t0, B = at t0 + pi/64 -> a = 2 is linear extrapolation to t0 + pi/32."""
import numpy as np, scipy.linalg as sl, os, json, time, resource
n = 2744; t00 = time.time(); HERE = os.path.dirname(os.path.abspath(__file__))
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
G = ld(os.environ['GPATH']); A = ld(os.environ['WA']); dB = ld(os.environ['WB']) - A
dC = (ld(os.environ['WC']) - A) if os.environ.get('WC') else None
def L_(a, b): X = A + a * dB; return X + b * dC if dC is not None else X
def f(a, b):
    L = L_(a, b); M = G + 0.5 * (L + L.T); return float(sl.eigh(M, subset_by_index=[0, 0], eigvals_only=True, check_finite=False, overwrite_a=True)[0])
ag = [float(x) for x in os.environ['AGRID'].split(',')]; bg = [float(x) for x in os.environ.get('BGRID', '0').split(',')] if dC is not None else [0.0]
hist = []
for a in ag:
    for b in bg: v = f(a, b); hist.append((a, b, v)); print('grid', a, b, v, round(time.time() - t00, 1), flush=True)
a0, b0, v0 = max(hist, key=lambda x: x[2]); ha = (ag[1] - ag[0]) / 2 if len(ag) > 1 else 0.25; hb = ((bg[1] - bg[0]) / 2 if len(bg) > 1 else 0.25) if dC is not None else 0.0
for it in range(6):
    imp = False
    for da, db in ((ha, 0), (-ha, 0), (0, hb), (0, -hb)):
        if da == 0 and db == 0: continue
        v = f(a0 + da, b0 + db); hist.append((a0 + da, b0 + db, v))
        if v > v0: a0, b0, v0, imp = a0 + da, b0 + db, v, True
    print('refine', it, a0, b0, v0, flush=True)
    if not imp: ha /= 2; hb /= 2
L = L_(a0, b0); np.ascontiguousarray(L).tofile(os.environ['OUT'])
ru = resource.getrusage(resource.RUSAGE_SELF)
json.dump(dict(GPATH=os.environ['GPATH'], WA=os.environ['WA'], WB=os.environ['WB'], WC=os.environ.get('WC'), best=dict(a=a0, b=b0, lmin=v0), hist=hist,
               maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00), open(os.path.join(HERE, os.environ['OUTJ']), 'w'), indent=1)
print('BEST', a0, b0, v0, flush=True)
