"""A96 stage 1: coherent H00(x) = d0^2 Z00^{<=K}(x) = -sum_{|k|_1<=K} k0^2 e^{ik.x} Zhat_k at probe points (half-plane modes + hermitian conjugate), and entry validation against direct bands. U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a96_common import *
KC = int(os.environ.get('KC', '16')); t00 = time.time()
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
MODES = [tuple(x) for x in json.load(open(A95 + '/modes.json'))['modes']]; mdict = {k: i for i, k in enumerate(MODES)}
REPG, GG, SGN, tot = build_maps(); log('maps', tot)
names = list(PTS); X = {nm: pt_x(PTS[nm]) for nm in names}
H = {nm: np.zeros((m, m), complex) for nm in names}
rng = np.random.default_rng(7); ents = [(0, 0)] + [(int(a), int(b)) for a, b in rng.integers(0, m, size=(5, 2))]
Zent = {nm: np.zeros(len(ents), complex) for nm in names}
half = [k for k in MODES if abs(k[0]) + abs(k[1]) <= KC and (k[0] > 0 or (k[0] == 0 and k[1] > 0))]; log('half modes', len(half))
for i, k in enumerate(half):
    Zk = full_zhat(k, mdict, REPG, GG, SGN); Zkd = Zk.conj().T.copy(); ze = np.array([Zk[a, b] for a, b in ents]); zed = np.array([Zkd[a, b] for a, b in ents])
    for nm in names:
        ph = np.exp(1j * (k[0] * X[nm][0] + k[1] * X[nm][1]))
        H[nm] -= k[0] ** 2 * (ph * Zk + np.conj(ph) * Zkd); Zent[nm] += ph * ze + np.conj(ph) * zed
    del Zk, Zkd
    if i % 10 == 0: log('mode', i, k)
for nm in names: np.save(f'{A96}/H00_{nm}.npy', H[nm])
del H
# validation vs direct bands: Z^{<=KC}(x)[a,b] (+ k=0 term) vs sum_r V S V^*
Z0 = full_zhat((0, 0), mdict, REPG, GG, SGN); z0 = np.array([Z0[a, b] for a, b in ents]); del Z0
S = np.load(OUT94 + '/S.npy'); bandof = np.empty(m, int); locin = np.empty(m, int)
for bi, bd in enumerate(bands):
    for t, a in enumerate(bd): bandof[a] = bi; locin[a] = t
need = sorted(set(int(bandof[a]) for e in ents for a in e)); rows = {}
for bi in need:
    Vb = loadb(bi)
    for e in ents:
        for a in e:
            if bandof[a] == bi: rows[a] = Vb[:, locin[a], :].copy()
    del Vb
val = {}
for nm in names:
    j = PTS[nm]
    if j[0] != int(j[0]): continue
    p = ALL.index((int(j[0]), int(j[1]))); dire = np.array([(rows[a][p] * S[p] * rows[b][p].conj()).sum() for a, b in ents]); mine = Zent[nm] + z0
    val[nm] = float(np.abs(mine - dire).max() / np.abs(dire).max()); 
json.dump(dict(validation_rel_maxerr=val, ents=ents, KC=KC), open(A96 + '/a96_valid.json', 'w'), indent=1); log('VALID', json.dumps(val)); log('DONE stage1')
