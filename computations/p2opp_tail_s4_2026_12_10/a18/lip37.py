"""A37: t0-Lipschitz data of the p = 3 multiplier family L(t0) = L0 + L1 cos t0 + L2 cos 2t0 (best witness in /tmp/ym35/p3):
L'(t0) = -L1 sin t0 - 2 L2 sin 2t0;  proved bound max_t ||L'||_op <= ||L1||_op + 2 ||L2||_op, plus sampled max over t0 grid (numeric).
Writes lip37.json."""
import numpy as np, scipy.linalg as sl, os, json, time, resource
n = 2744; D = '/tmp/ym35/p3'; HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
L1 = np.fromfile(f'{D}/Lbest1.bin').reshape(n, n); L2 = np.fromfile(f'{D}/Lbest2.bin').reshape(n, n)
def op(A): e = sl.eigvalsh(A, check_finite=False); return float(max(abs(e[0]), abs(e[-1])))
o = dict(L1_op=op(L1), L2_op=op(L2)); o['bound'] = o['L1_op'] + 2 * o['L2_op']
ts = np.linspace(0, np.pi, int(os.environ.get('NT37', '9'))); s = []
for t in ts: s.append(op(-np.sin(t) * L1 - 2 * np.sin(2 * t) * L2))
o['grid'] = ts.tolist(); o['Lprime_op_grid'] = s; o['Lprime_op_max_sampled'] = max(s); o['argmax'] = float(ts[int(np.argmax(s))])
o['wall_s'] = time.time() - t00; o['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
json.dump(o, open(os.path.join(HERE, 'lip37.json'), 'w'), indent=1); print(json.dumps(o))
