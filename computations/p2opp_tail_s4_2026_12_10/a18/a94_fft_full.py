import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl, scipy.fft as sfft
C0c = 0.715; pi = math.pi; N = 304; t00 = time.time(); STG = '/tmp/ym35/a88/B00.tmp'; FOUR = '/tmp/ym35/a87/four'
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]
GD = []  # D4 elements acting on b00: (f, pl, sg) with A_{f q} = W A_q W^T, W[pl[i], i] = sg[i]
for gi, (p, e, f) in enumerate(GL):
    b, pl, sg = BM[gi][b00]; assert b == b00; GD.append((f, np.asarray(pl), np.asarray(sg, float)))

"""A94 Goal 2 (a94_fft_full.py): FULL chunked 304x304 fft2 of Z00 (1468 x 1468) on T^2 from the 5929 certified Delta_2D rank-r factors, orbit-reduced. U(1)-false.
Pass 1: transpose factors into orbit-closed row-band files /tmp/ym35/a94/band_*.bin ([point][row][RMAX], zero-padded) + s (5929 x RMAX).
Pass 2: for band pairs A <= B: Z(y)[A,B] on Delta (batched), entry-pair orbit reps only, torus values by the proved symmetry Z(fy+s(pi,pi))[a,b] = sg sg Z(y)[pl^-1 a, pl^-1 b],
fft2 per rep, Q(k) += |F|^2/|Stab| (+ Q(-k) for A < B by Hermiticity |Zhat_k[b,a]| = |Zhat_{-k}[a,b]|). Then P(k) = ||Zhat_k||_F^2 = sum_g Q(f_g k) (Lemma O, proved).
Parseval: sum_k P(k) vs (1/N^2) sum_torus ||Z(x)||_F^2 computed from the factors. Checkpoint per band A (Q partial saved)."""
BW = int(os.environ.get('BW', '24')); OUT = '/tmp/ym35/a94'; RMAX = 46
seen = np.full(m, -1); orbits = []
for i in range(m):
    if seen[i] >= 0: continue
    o = {i}; fr = [i]
    while fr:
        a = fr.pop(); 
        for f, pl, sg in GD:
            b = int(pl[a])
            if b not in o: o.add(b); fr.append(b)
    for a in o: seen[a] = len(orbits)
    orbits.append(sorted(o))
bands = []; cur = []
for o in orbits:
    cur += o
    if len(cur) >= BW: bands.append(sorted(cur)); cur = []
if cur: bands.append(sorted(cur))
nb = len(bands); log('bands', nb, [len(b) for b in bands][:5])
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]; P_ = len(ALL)
recs = {tuple(json.loads(l)['jk']): json.loads(l) for l in open(FOUR + '/ckpt.jsonl')}
if not os.path.exists(OUT + '/bands_done'):
    fhs = [open(f'{OUT}/band_{bi}.bin', 'wb') for bi in range(nb)]; S = np.zeros((P_, RMAX)); EF = np.zeros(P_)
    for p, (j, k) in enumerate(ALL):
        F = np.load(f'{FOUR}/p_{j}_{k}.npy'); w = F[0].real; r = len(w); s = -(w / w[-1]) ** 7; s[-1] = C0c; S[p, RMAX - r:] = s; EF[p] = float(np.sum(s ** 2))
        for bi, bd in enumerate(bands):
            Vb = np.zeros((len(bd), RMAX), complex); Vb[:, RMAX - r:] = F[1 + np.array(bd)]; fhs[bi].write(Vb.tobytes())
    for fh in fhs: fh.close()
    np.save(OUT + '/S.npy', S); np.save(OUT + '/EF.npy', EF); open(OUT + '/bands_done', 'w').write('ok')
    log('pass1 done')
S = np.load(OUT + '/S.npy'); EF = np.load(OUT + '/EF.npy')
def loadb(bi): return np.fromfile(f'{OUT}/band_{bi}.bin', complex).reshape(P_, len(bands[bi]), RMAX)
fj = [np.array([f((a, b)) for a, b in ALL]) for f, pl, sg in GD]
TGT = [[((fj[g][:, 0] + sh) % N, (fj[g][:, 1] + sh) % N) for sh in (0, N // 2)] for g in range(len(GD))]
mult = np.zeros(P_)
img = [set() for _ in range(P_)]
for g in range(len(GD)):
    for ta, tb in TGT[g]:
        for p in range(P_): img[p].add((int(ta[p]), int(tb[p])))
mult = np.array([len(s_) for s_ in img], float); assert mult.sum() == N * N; del img
Es = float(np.sum(mult * EF)) / N ** 2
def locmaps(bd):
    loc = {a: t for t, a in enumerate(bd)}; inv = []; sgn = []
    for f, pl, sg in GD:
        lp = np.array([loc[int(pl[a])] for a in bd]); iv = np.empty_like(lp); iv[lp] = np.arange(len(bd)); inv.append(iv); sgn.append(np.asarray(sg[bd], float))
    return inv, sgn
LM = [locmaps(bd) for bd in bands]
FWD = [[np.argsort(iv).tolist() for iv in lm[0]] for lm in LM]
ck = OUT + '/qck.npz'; Q = np.zeros((N, N)); start = 0; nrep_tot = 0; tfft = 0.0
if os.path.exists(ck): z = np.load(ck); Q = z['Q']; start = int(z['next']); nrep_tot = int(z['nrep'])
neg = (-np.arange(N)) % N
for A in range(start, nb):
    VA = loadb(A); invA, sgA = LM[A]
    for B in range(A, nb):
        VB = VA if B == A else loadb(B); invB, sgB = LM[B]
        ZAB = np.matmul(VA * S[:, None, :], VB.conj().transpose(0, 2, 1))  # (P_, nA, nB)
        nA, nB = ZAB.shape[1], ZAB.shape[2]; done = np.zeros((nA, nB), bool); reps = []; stabs = []; FA_ = FWD[A]; FB_ = FWD[B]
        for a in range(nA):
            for b in range(nB):
                if done[a, b]: continue
                st = 0
                for g in range(len(GD)):
                    im = (FA_[g][a], FB_[g][b]); done[im] = True; st += (im == (a, b))
                reps.append((a, b)); stabs.append(st)
        ra = np.array([x for x, y in reps]); rb = np.array([y for x, y in reps]); stabs = np.array(stabs, float); nrep_tot += len(reps)
        QAB = np.zeros((N, N))
        for c0 in range(0, len(reps), 64):
            sa = ra[c0:c0 + 64]; sb = rb[c0:c0 + 64]; X = np.empty((len(sa), N, N), complex)
            for g in range(len(GD)):
                a0 = invA[g][sa]; b0 = invB[g][sb]; vals = (ZAB[:, a0, b0] * (sgA[g][a0] * sgB[g][b0])[None, :]).T
                for ta, tb in TGT[g]: X[:, ta, tb] = vals
            t = time.time(); Fh = sfft.fft2(X, axes=(1, 2), workers=1) / N ** 2; tfft += time.time() - t
            QAB += np.tensordot(1.0 / stabs[c0:c0 + 64], np.abs(Fh) ** 2, axes=1); del X, Fh
        Q += QAB
        if B > A: Q += QAB[neg][:, neg]
        del ZAB
    np.savez(ck, Q=Q, next=A + 1, nrep=nrep_tot); log('BAND', A, '/', nb, 'reps', nrep_tot)
P = np.zeros((N, N))
for f, pl, sg in GD:
    ia = np.empty((N, N), int); ib = np.empty((N, N), int)
    for u in range(N):
        for v in range(N): fa, fb = f((u, v)); ia[u, v] = fa % N; ib[u, v] = fb % N
    P += Q[ia, ib]
np.save(OUT + '/Pk.npy', P)
ks = (np.arange(N) + N // 2) % N - N // 2; K0, K1 = np.meshgrid(ks, ks, indexing='ij'); odd = (K0 + K1) % 2 != 0; sk = np.sqrt(P); L1 = np.abs(K0) + np.abs(K1)
Ek = float(P.sum()); W2 = 4.1114
s0 = float(sk.sum()); s2 = float((K0.astype(float) ** 2 * sk).sum()); s2b = float((K1.astype(float) ** 2 * sk).sum()); s11 = float((np.abs(K0 * K1).astype(float) * sk).sum())
out = dict(label='Lemma O/symmetry proved; fft2/Parseval/sums rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', N=N, bands=nb, band_width=BW, n_reps=nrep_tot,
    E_spatial=Es, E_spectral=Ek, parseval_rel=abs(Es - Ek) / Es, odd_energy_rel=float(P[odd].sum() / Ek), sym_k0k1_rel=float(np.abs(P - P.T).max() / P.max()),
    sum_Zhat_F=s0, sum_k0sq_Zhat_F=s2, sum_k1sq_Zhat_F=s2b, sum_absk0k1_Zhat_F=s11,
    decay_max_by_L1={str(r): float(sk[L1 == r].max()) for r in (0, 2, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 152, 200, 300)},
    floor_max_L1_ge_64=float(sk[L1 >= 64].max()), sum_k0sq_L1_ge_64=float((K0.astype(float) ** 2 * sk)[L1 >= 64].sum()),
    top_coeffs=[dict(k=[int(K0.flat[i]), int(K1.flat[i])], F=float(sk.flat[i])) for i in np.argsort(-sk.ravel())[:12]],
    sec_fft=tfft, maxrss_MiB=rss(), wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a94_fft_full.json'), 'w'), indent=1); log('OUT', json.dumps(out))
