"""A61 pass 2: rebuild ALL 85 harmonics A_{q0,q1} from the 16 stored representatives with the A56 signed single-link maps
W_R: (s,a,b) -> (s,a,s-b) (-1)^b  [(q0,q1) -> (q0,-q1)],  W_X: (s,a,b) -> (s,b,a)  [(q0,q1) -> (q1,q0)]; <R, X> = D4 (order 8) on Z^2, -I = (RX)^2.
A_{g q}[g k] = W_g A_q[k] W_g^T (4-fold tensor power, block-to-block signed permutation).  Checks: (i) consistency of all words g reaching the same image
(stabilisers) and Hermiticity A_{-q} = A_q^dagger (via -I in D4, an independent route); (ii) MODE=pts: T_rebuilt(t) = sum_85 A_q e^{i q.t} vs the texb22 builds
on disk (6 interior + 3 edge nodes + p6); (iii) MODE=edge: sum_{q1} A_{q0,q1} vs the A46 1D fit A_{q0} (/tmp/ym35/a46/Aq.bin; fit residual ~8.5e-13).
Frobenius residuals per block (Frobenius >= op).  rigorous* (float) / numeric.  -> a61_verify_<MODE>.json"""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time(); MODE = os.environ.get('MODE', 'pts')
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
d = 14; idx = [tuple(int(x) for x in t) for t in BL.idx]; pos = {t: i for i, t in enumerate(idx)}; keys = list(BL.keys); kidx = {tuple(k): i for i, k in enumerate(keys)}
nG = d ** 4; posb = np.empty(nG, np.int64); blkof = np.empty(nG, np.int64)
for b, k in enumerate(keys): I = BL.BLK[k]; posb[I] = np.arange(len(I)); blkof[I] = b
S = '/tmp/ym35/a61/Aq2d'; off = np.load(S + '/A2d_off.npy'); tot = int(off[-1]); REPS = [tuple(q) for q in json.load(open(S + '/A2d.json'))['reps']]
FA = open(S + '/A2d.bin', 'rb')
def rep_blk(r, b):
    m = len(BL.BLK[keys[b]]); FA.seek((r * tot + int(off[b])) * 16); return np.frombuffer(FA.read(m * m * 16), np.complex128).reshape(m, m)
gR = (np.array([pos[(s, a, s - b)] for s, a, b in idx]), np.array([(-1.0) ** b for s, a, b in idx]), lambda q: (q[0], -q[1]))
gX = (np.array([pos[(s, b, a)] for s, a, b in idx]), np.ones(d), lambda q: (q[1], q[0]))
def comp(g1, g2):   # first g1 then g2
    p1, e1, f1 = g1; p2, e2, f2 = g2; return (p2[p1], e1 * e2[p1], lambda q, f1=f1, f2=f2: f2(f1(q)))
E = (np.arange(d), np.ones(d), lambda q: q); G = {(1, 2): E}; fr = [E]
while fr:
    nf = []
    for g in fr:
        for h in (gR, gX):
            c = comp(g, h); key = c[2]((1, 2))
            if key not in G: G[key] = c; nf.append(c)
    fr = nf
assert len(G) == 8; GL = list(G.values())
# block maps: for each g, source block b -> (target block, local permutation, signs)
A4 = None; BM = []
for p, e, f in GL:
    mp = {}
    for b, k in enumerate(keys):
        I = BL.BLK[k]; L = np.array(np.unravel_index(I, (d,) * 4)); J = np.ravel_multi_index(p[L], (d,) * 4); sg = np.prod(e[L], axis=0)
        tb = blkof[J]; assert np.all(tb == tb[0]); mp[int(tb[0])] = (b, posb[J], sg)
    BM.append(mp)
def image(gi, r, kp):
    b, pl, sg = BM[gi][kp]; A = rep_blk(r, b); B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
PI = np.pi
PTS = dict(p1=((PI / 4, PI / 4), '/tmp/ym35/a54/p1'), p2=((PI / 2, PI / 4), '/tmp/ym35/a54/p2'), p4=((PI / 2, PI / 2), '/tmp/ym35/a54/p4'),
           p9=((PI / 2, -PI / 4), '/tmp/ym35/a54/p9'), p10=((PI / 4, -PI / 4), '/tmp/ym35/a54/p10'), p11=((PI / 4, PI / 2), '/tmp/ym35/a56/p11'),
           p6=((3 * PI / 16, PI), '/tmp/ym35/a54/p6'), e00=((0.0, 0.0), HERE + '/data27/tc00'), eh0=((PI / 2, 0.0), HERE + '/data27/tch0'), ep0=((PI, 0.0), HERE + '/data27/tcp0'))
for nm, (t, Dd) in PTS.items(): assert np.array_equal(np.load(Dd + '/texb_SP4_off.npy'), off), nm
FD = {nm: open(Dd + '/texb_SP4.bin', 'rb') for nm, (t, Dd) in PTS.items()}
def disk(nm, b):
    m = len(BL.BLK[keys[b]]); f = FD[nm]; f.seek((tot + int(off[b])) * 16); A = np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m); return 0.5 * (A + A.conj().T)
F46 = open('/tmp/ym35/a46/Aq.bin', 'rb')
def a46(q0, b):
    m = len(BL.BLK[keys[b]]); F46.seek((q0 * tot + int(off[b])) * 16); return np.frombuffer(F46.read(m * m * 16), np.complex128).reshape(m, m)
stab = 0.0; hermd = 0.0; imgs = set(); res = {}; ref = {}
for kp in range(len(keys)):
    m = len(BL.BLK[keys[kp]]); acc = {nm: np.zeros((m, m), complex) for nm in (PTS if MODE == 'pts' else range(7))}
    for r, q in enumerate(REPS):
        seen = {}
        for gi, (p, e, f) in enumerate(GL):
            qq = f(q); B = image(gi, r, kp)
            if qq in seen: stab = max(stab, float(np.abs(B - seen[qq]).max())); continue
            seen[qq] = B; imgs.add(qq)
            if qq == (-q[0], -q[1]) and q != (0, 0): hermd = max(hermd, float(np.abs(B - rep_blk(r, kp).conj().T).max()))
            if MODE == 'pts':
                for nm, (t, Dd) in PTS.items(): acc[nm] += np.exp(1j * (qq[0] * t[0] + qq[1] * t[1])) * B
            elif qq[0] >= 0: acc[qq[0]] += B
        del seen
    for nm in acc:
        Rf = disk(nm, kp) if MODE == 'pts' else a46(nm, kp); x = float(np.linalg.norm(acc[nm] - Rf)); y = float(np.linalg.norm(Rf))
        res[nm] = max(res.get(nm, 0.0), x); ref[nm] = max(ref.get(nm, 0.0), y)
    del acc
    if kp % 20 == 0: print('blk', kp, m, json.dumps(res), 'stab', stab, 'herm', hermd, 'wall', round(time.time() - t00), flush=True)
out = dict(mode=MODE, n_images=len(imgs), group_order=len(GL), stabiliser_consistency_max=stab, herm_via_minusI_max=hermd,
           resid_fro_max_block={str(k): v for k, v in res.items()}, ref_fro_max_block={str(k): v for k, v in ref.items()},
           points={nm: t for nm, (t, Dd) in PTS.items()} if MODE == 'pts' else None)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'a61_verify_{MODE}.json'), 'w'), indent=1); print('DONE', json.dumps(out), flush=True)
