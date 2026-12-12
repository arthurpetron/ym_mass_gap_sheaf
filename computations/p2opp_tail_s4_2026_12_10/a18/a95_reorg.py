"""A95 stage 1b: reorganize stored rep values pair-major -> mode-major files /tmp/ym35/a95/modef/m_<j>.bin (complex128, global rep order). U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_bands import *
A95 = '/tmp/ym35/a95'; REPD = A95 + '/reps'; MOD = A95 + '/modef'; os.makedirs(MOD, exist_ok=True); t00 = time.time()
MODES = [tuple(x) for x in json.load(open(A95 + '/modes.json'))['modes']]; nM = len(MODES); CH = 100
pl = [(A, B) for A in range(nbands) for B in range(A, nbands)]
nr = [int(np.load(f'{REPD}/pair_{A}_{B}.npz')['ra'].shape[0]) for (A, B) in pl]; tot = sum(nr); print('tot reps', tot, 'modes', nM, flush=True)
for c0 in range(0, nM, CH):
    c1 = min(nM, c0 + CH); buf = np.empty((c1 - c0, tot), complex); o = 0
    for (A, B), k in zip(pl, nr):
        V = np.load(f'{REPD}/pair_{A}_{B}.npz')['VAL']; buf[:, o:o + k] = V[:, c0:c1].T; o += k
    for j in range(c0, c1): buf[j - c0].tofile(f'{MOD}/m_{j}.bin')
    print('chunk', c0, 'wall', round(time.time() - t00, 1), 'rss', rss(), flush=True)
print('DONE reorg tot', tot)
