import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_bands import *
S = np.load(OUT94 + '/S.npy'); out = {}
pts = [(39, 39), (38, 38)]; idx = [ALL.index(p) for p in pts]; V = {p: np.zeros((m, RMAX), complex) for p in pts}
for bi, bd in enumerate(bands):
    Vb = loadb(bi)
    for p, i in zip(pts, idx): V[p][bd, :] = Vb[i]
    del Vb
for p, i in zip(pts, idx):
    G = V[p].conj().T @ V[p]; s = S[i]; fro2 = float((np.outer(s, s) * np.abs(G) ** 2).sum()); out[str(p)] = dict(fro_Z=math.sqrt(fro2), tr_Z=float(((V[p] * s[None, :]) * V[p].conj()).sum().real))
print(json.dumps(out), 'rss', rss()); json.dump(out, open('/tmp/ym35/a96/a96_zfro.json', 'w'))
