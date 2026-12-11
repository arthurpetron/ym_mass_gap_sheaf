"""A25 gap closure: convex family L(t) = t L1 + (1 - t) L2 of two K-real multipliers at the off-centre twist (NUMERIC scan; certificate via verify25.py).
lambda_min(G'(psi) + L(t)) is concave in t, so the min over a psi grid is concave in t.  Writes DATA25/<out>_t<t>.bin for the requested save values.
usage: combo25.py L1spec L2spec t1,t2,... psi1,psi2,... [save_t1,...]   (env DATA25, BTAG, TAG, OUT)"""
import numpy as np, sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common25 import *
s1, s2 = sys.argv[1], sys.argv[2]; ts = [float(x) for x in sys.argv[3].split(',')]; ps = [float(x) for x in sys.argv[4].split(',')]
saves = [float(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else []; TAG = os.environ.get('TAG', 'c'); OUT = os.environ.get('OUT', 'Lcombo')
L1 = loadL(s1); L2 = loadL(s2); rows = []; t0 = time.time()
for p in ps:
    G = Gp(p); row = dict(psi=p)
    for t in ts:
        A = G + t * L1; A += (1 - t) * L2; row[str(t)] = float(np.linalg.eigvalsh(A)[0]); del A
    rows.append(row); print(row, 'wall', round(time.time() - t0), flush=True); del G
mins = {str(t): min(r[str(t)] for r in rows) for t in ts}
for t in saves:
    (t * L1 + (1 - t) * L2).tofile(os.path.join(DATA25, f'{OUT}_t{t}.bin'))
r_ = resource.getrusage(resource.RUSAGE_SELF)
json.dump(dict(L1=s1, L2=s2, ts=ts, psis=ps, rows=rows, grid_min=mins, saved=saves, cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, note='NUMERIC scan'),
          open(os.path.join(HERE, f'combo25_{TAG}.json'), 'w'), indent=1); print('MINS', mins, flush=True); res('end')
