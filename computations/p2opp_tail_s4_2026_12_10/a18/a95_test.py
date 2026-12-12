"""A95 stage 2a: assembly validation: Hermiticity / Parseval vs A94b Pk, direct-DFT entry check, D4 covariance. U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_lib import *
t00 = time.time(); MODES = [tuple(x) for x in json.load(open(A95 + '/modes.json'))['modes']]; mdict = {k: i for i, k in enumerate(MODES)}
REPG, GG, SGN, tot = build_maps(); print('maps', tot, 'wall', round(time.time() - t00, 1), 'rss', rss(), flush=True)
Pk = np.load(OUT94 + '/Pk.npy'); rng = np.random.default_rng(7)
bandof = np.empty(m, int); locin = np.empty(m, int)
for bi, bd in enumerate(bands):
    for t, a in enumerate(bd): bandof[a] = bi; locin[a] = t
S = np.load(OUT94 + '/S.npy')
fj = [np.array([f((a, b)) for a, b in ALL]) for f, pl_, sg in GD]
ents = [(int(a), int(b)) for a, b in rng.integers(0, m, size=(8, 2))] + [(0, 0)]
def zrows(idxs):
    rows = {}
    for bi in sorted(set(int(bandof[i]) for i in idxs)):
        Vb = loadb(bi)
        for i in idxs:
            if bandof[i] == bi: rows[i] = Vb[:, locin[i], :].copy()
        del Vb
    return rows
direct = {}  # (entry, mode) -> value
modes_t = [(0, 0), (2, 0), (1, 1), (4, 2), (12, 8)]
for (a, b) in ents:
    pre = []; need = set()
    for g in range(len(GD)):
        pg = GD[g][1]; a0 = int(np.where(pg == a)[0][0]); b0 = int(np.where(pg == b)[0][0]); pre.append((a0, b0)); need |= {a0, b0}
    rows = zrows(sorted(need)); T = np.zeros((N, N), complex)
    for g, (a0, b0) in enumerate(pre):
        zv = (rows[a0] * S * rows[b0].conj()).sum(axis=1) * (GD[g][2][a0] * GD[g][2][b0])
        for sh in (0, N // 2): T[(fj[g][:, 0] + sh) % N, (fj[g][:, 1] + sh) % N] = zv
    ix = np.arange(N)
    for k in modes_t:
        E = np.exp(-2j * np.pi * (k[0] * ix[:, None] + k[1] * ix[None, :]) / N); direct[((a, b), k)] = (T * E).sum() / N ** 2
    del rows, T
print('direct entries done wall', round(time.time() - t00, 1), flush=True)
res = {}
for k in modes_t:
    Zk = full_zhat(k, mdict, REPG, GG, SGN); Zmk = full_zhat((-k[0], -k[1]), mdict, REPG, GG, SGN)
    herm = float(np.abs(Zmk - Zk.conj().T).max() / np.abs(Zk).max()); fro2 = float(np.linalg.norm(Zk) ** 2); pk = float(Pk[k[0] % N, k[1] % N])
    dd = max(abs(Zk[a, b] - direct[((a, b), k)]) for (a, b) in ents) / np.abs(Zk).max()
    res[str(k)] = dict(herm_rel=herm, fro2=fro2, Pk=pk, parseval_rel=abs(fro2 - pk) / pk, direct_entry_rel=float(dd), maxabs=float(np.abs(Zk).max()), antiherm_frac=float(np.linalg.norm(Zk - Zk.conj().T) / np.linalg.norm(Zk)))
    print(k, json.dumps(res[str(k)]), 'wall', round(time.time() - t00, 1), 'rss', rss(), flush=True)
# D4 covariance on the orbit of (4,2): Zhat_{f k} = W Zhat_k W^T  (W[pl[i], i] = sg[i])
k = (4, 2); Zk = full_zhat(k, mdict, REPG, GG, SGN); cov = []
for g, (f, pl_, sg) in enumerate(GD):
    kk = f(k); Zf = full_zhat(kk, mdict, REPG, GG, SGN); Wz = np.empty_like(Zk); Wz[np.ix_(pl_, pl_)] = sg[:, None] * Zk * sg[None, :]
    cov.append(float(np.abs(Zf - Wz).max() / np.abs(Zk).max()))
print('D4 covariance rel', cov)
json.dump(dict(res=res, covariance=cov, entries=ents), open(os.path.join(HERE, 'a95_test.json'), 'w'), indent=1)
