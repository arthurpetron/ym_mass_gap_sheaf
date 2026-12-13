"""A117 (a117_gt.py; copy of a115_gt.py with output dir env SDIR, default /tmp/ym35/a117; j = 0 written too and checked against env G0CHK): transported corner matrices Gt(t0, pi/64, pi/2 + d) = U'(d) G'(pi/2 + d) U'(d)^T from a build25 psi-cache (env KD, default A113 k11 = (3pi/4 + pi/64, pi/64)),
d from env DLIST (multiples of pi/16), saved to /tmp/ym35/a115/Gt<TAG>_<d>.bin (scratch, not committed); cross-check d = pi/16 against A113's Gt11_+0.196350.bin.  U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import *
import json, time, resource
t00 = time.time(); S = os.environ.get('SDIR', '/tmp/ym35/a117'); os.makedirs(S, exist_ok=True); KD = os.environ.get('KD', '/tmp/ym35/a113/k11'); TG = os.environ.get('TAG', '11'); out = dict(KD=KD, files={})
for j in [int(x) for x in os.environ.get('DLIST', '2,4,6,8').split(',')]:
    dl = j * PI / 16; p = f'{S}/Gt{TG}_{dl:+.6f}.bin'
    if os.path.exists(p) and os.path.getsize(p) == n * n * 8: out['files'][str(j)] = p; continue
    T = Gt(KD, dl); sv(p, T); out['files'][str(j)] = p; del T; gc.collect(); print(j, p, time.time() - t00, mem(), flush=True)
if os.environ.get('G0CHK'):
    T = ld(f'{S}/Gt{TG}_{0.0:+.6f}.bin'); R = ld(os.environ['G0CHK']); out['check_j0_vs_G0CHK_maxabs'] = float(np.abs(T - R).max()); out['G0CHK_maxabs'] = float(np.abs(R).max()); del T, R
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=mem())
json.dump(out, open(os.path.join(HERE, os.environ.get('OUTJ', 'a117_gt.json')), 'w'), indent=1); print('DONE', json.dumps(out), flush=True)
