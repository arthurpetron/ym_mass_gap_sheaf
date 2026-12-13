"""A114 (a114_gt.py): transported corner matrices Gt(3pi/4, pi/64, pi/2 + d) = U'(d) G'(pi/2 + d) U'(d)^T from build k01 (A112), d from env DLIST (multiples of pi/16),
saved to /tmp/ym35/a114/Gt01_<d>.bin (scratch, not committed); cross-check d = pi/16 against A112's Gt01_+0.196350.bin.  U(1)-false."""
import numpy as np, os, json, time, resource, gc, math
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import *
t00 = time.time(); S = '/tmp/ym35/a114'; os.makedirs(S, exist_ok=True); out = dict(files={})
for j in [int(x) for x in os.environ.get('DLIST', '2,4,6,8').split(',')]:
    dl = j * PI / 16; T = Gt('/tmp/ym35/a112/k01', dl); p = f'{S}/Gt01_{dl:+.6f}.bin'; sv(p, T); out['files'][str(j)] = p; del T; gc.collect(); print(j, p, time.time() - t00, mem(), flush=True)
T = Gt('/tmp/ym35/a112/k01', PI / 16); out['check_pi16_vs_A112_maxabs'] = float(np.abs(T - ld('/tmp/ym35/a112/Gt01_+0.196350.bin')).max()); del T
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, os.environ.get('OUTJ', 'a114_gt.json')), 'w'), indent=1); print('DONE', json.dumps(out), flush=True)
