"""A62 shared loader: 16 rep harmonics of T_ex (A61, /tmp/ym35/a61/Aq2d) + D4 block maps (A56 W_R, W_X), as in a61_verify.py."""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
d = 14; idx = [tuple(int(x) for x in t) for t in BL.idx]; pos = {t: i for i, t in enumerate(idx)}; keys = list(BL.keys)
nG = d ** 4; posb = np.empty(nG, np.int64); blkof = np.empty(nG, np.int64)
for b, k in enumerate(keys): I = BL.BLK[k]; posb[I] = np.arange(len(I)); blkof[I] = b
S = '/tmp/ym35/a61/Aq2d'; off = np.load(S + '/A2d_off.npy'); tot = int(off[-1]); REPS = [tuple(q) for q in json.load(open(S + '/A2d.json'))['reps']]
sizes = [len(BL.BLK[k]) for k in keys]
FA = open(S + '/A2d.bin', 'rb')
def rep_blk(r, b):
    m = sizes[b]; FA.seek((r * tot + int(off[b])) * 16); return np.frombuffer(FA.read(m * m * 16), np.complex128).reshape(m, m)
gR = (np.array([pos[(s, a, s - b)] for s, a, b in idx]), np.array([(-1.0) ** b for s, a, b in idx]), lambda q: (q[0], -q[1]))
gX = (np.array([pos[(s, b, a)] for s, a, b in idx]), np.ones(d), lambda q: (q[1], q[0]))
def comp(g1, g2):
    p1, e1, f1 = g1; p2, e2, f2 = g2; return (p2[p1], e1 * e2[p1], lambda q, f1=f1, f2=f2: f2(f1(q)))
E = (np.arange(d), np.ones(d), lambda q: q); G = {(1, 2): E}; fr = [E]
while fr:
    nf = []
    for g in fr:
        for h in (gR, gX):
            c = comp(g, h); key = c[2]((1, 2))
            if key not in G: G[key] = c; nf.append(c)
    fr = nf
assert len(G) == 8; GL = list(G.values()); BM = []
for p, e, f in GL:
    mp = {}
    for b, k in enumerate(keys):
        I = BL.BLK[k]; L = np.array(np.unravel_index(I, (d,) * 4)); J = np.ravel_multi_index(p[L], (d,) * 4); sg = np.prod(e[L], axis=0)
        tb = blkof[J]; assert np.all(tb == tb[0]); mp[int(tb[0])] = (b, posb[J], sg)
    BM.append(mp)
def harm_list(kp):
    """distinct (q, r, gi) images contributing to block kp: A_{g q_r}[kp] = W_g A_{q_r}[src] W_g^T"""
    out = []
    for r, q in enumerate(REPS):
        seen = set()
        for gi, (p, e, f) in enumerate(GL):
            qq = f(q)
            if qq in seen: continue
            seen.add(qq); out.append((qq, r, gi))
    return out
def image(gi, r, kp):
    b, pl, sg = BM[gi][kp]; A = rep_blk(r, b); B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
