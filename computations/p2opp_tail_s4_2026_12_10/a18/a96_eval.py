"""A96 stage 2: cF and exact c_op of the coherent H00(x_B) at probe points. U(1)-false, rigorous* (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a96_common import *
t00 = time.time(); out = {}
for nm in PTS:
    Y = np.load(f'{A96}/H00_{nm}.npy'); herm = float(np.abs(Y - Y.conj().T).max() / np.abs(Y).max()); Y = 0.5 * (Y + Y.conj().T)
    t1 = time.time(); rec = cF_cop(Y); rec.update(herm_asym=herm, secs=round(time.time() - t1, 1), j=PTS[nm]); out[nm] = rec
    print(nm, json.dumps(rec), 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
    json.dump(out, open(A96 + '/a96_eval' + os.environ.get('PTSET', '') + '.json', 'w'), indent=1)
print('DONE stage2')
