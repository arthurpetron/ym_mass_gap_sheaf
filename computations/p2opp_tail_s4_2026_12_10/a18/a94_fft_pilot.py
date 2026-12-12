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

"""A94 Goal 2 pilot (a94_fft_pilot.py): chunked 304x304 fft2 of an orbit-closed principal sub-block Z00[A,A] on the FULL torus, rebuilt from the 5929
certified Delta_2D rank-r factors (/tmp/ym35/a87/four) by the proved matrix-level symmetry Z(f y + s(pi,pi)) = W_f Z(y) W_f^T (a94_sym.py). U(1)-false.
Checks: every torus grid point filled; multiply-hit boundary points agree (grid-level symmetry); Parseval (spatial vs spectral energy);
odd-(k0+k1) coefficients vanish; orbit-rep reduction P(k) = sum_g Q(f_g k) with Q = sum_reps |F_rep|^2/|Stab| reproduces the direct P(k).
Output: timings -> projected cost of the full 1468^2 chunked fft2 (direct and orbit-reduced)."""
A_TARGET = int(os.environ.get('ATGT', '16'))
# index orbits of the 8 D4 permutations on b00
seen = np.full(m, -1); orbits = []
for i in range(m):
    if seen[i] >= 0: continue
    o = sorted(set(int(pl[i]) for f, pl, sg in GD) | {i}); clo = True
    while clo:
        clo = False
        for a in list(o):
            for f, pl, sg in GD:
                if int(pl[a]) not in o: o.append(int(pl[a])); clo = True
        o = sorted(set(o))
    for a in o: seen[a] = len(orbits)
    orbits.append(o)
osz = [len(o) for o in orbits]; log('orbits', len(orbits), 'sizes', {s: osz.count(s) for s in set(osz)})
F00 = np.load(FOUR + '/p_0_0.npy'); v0 = np.abs(F00[1:, -1]); order = np.argsort(-v0)
A = []
for i in order:
    if len(A) >= A_TARGET: break
    if int(i) in A: continue
    A += orbits[seen[i]]
A = sorted(A); n = len(A); loc = {a: t for t, a in enumerate(A)}
LG = [(f, np.array([loc[int(pl[a])] for a in A]), sg[A]) for f, pl, sg in GD]
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]; P_ = len(ALL)
t = time.time(); ZA = np.empty((P_, n, n), complex); tau = np.empty(P_); FE = 0.0; recs = {tuple(json.loads(l)['jk']): json.loads(l) for l in open(FOUR + '/ckpt.jsonl')}
for p, (j, k) in enumerate(ALL):
    F = np.load(f'{FOUR}/p_{j}_{k}.npy', mmap_mode='r'); w = np.array(F[0].real); VA = np.array(F[1 + np.array(A)])
    s = -(w / w[-1]) ** 7; s[-1] = C0c; ZA[p] = (VA * s) @ VA.conj().T; tau[p] = recs[(j, k)]['tailF_bound']
t_rows = time.time() - t; log('rows read', n, t_rows)
X = np.zeros((n, n, N, N), complex); cnt = np.zeros((N, N), np.int16); maxdis = 0.0
jj = np.array([a for a, b in ALL]); kk = np.array([b for a, b in ALL])
for f, lp, ls in LG:
    Y = np.empty_like(ZA); Y[:, lp[:, None], lp[None, :]] = ls[None, :, None] * ZA * ls[None, None, :]
    fj = np.array([f((a, b)) for a, b in ALL])
    for sh in (0, N // 2):
        ta = (fj[:, 0] + sh) % N; tb = (fj[:, 1] + sh) % N
        hit = cnt[ta, tb] > 0
        if hit.any(): maxdis = max(maxdis, float(np.abs(X[:, :, ta[hit], tb[hit]] - np.moveaxis(Y[hit], 0, -1)).max()))
        X[:, :, ta, tb] = np.moveaxis(Y, 0, -1); cnt[ta, tb] += 1
del Y
log('filled', int((cnt > 0).sum()), 'maxdis', maxdis)
Es = float(np.sum(np.abs(X) ** 2)) / N ** 2
t = time.time(); Pk = np.zeros((N, N)); FA = np.empty((n, n), object)
for a in range(n):
    for b in range(n):
        Fh = sfft.fft2(X[a, b], workers=1) / N ** 2; X[a, b] = Fh; Pk += np.abs(Fh) ** 2
t_fft = (time.time() - t) / (n * n); Ek = float(Pk.sum())
ks = (np.arange(N) + N // 2) % N - N // 2; K0, K1 = np.meshgrid(ks, ks, indexing='ij'); odd = (K0 + K1) % 2 != 0
# orbit-rep reduction check on pairs
pairseen = {}; Q = np.zeros((N, N)); nrep = 0
for a in range(n):
    for b in range(n):
        if (a, b) in pairseen: continue
        orb = set(); stab = 0
        for f, lp, ls in LG:
            im = (int(lp[a]), int(lp[b])); orb.add(im); stab += (im == (a, b))
        for e in orb: pairseen[e] = 1
        Q += np.abs(X[a, b]) ** 2 / stab; nrep += 1
Pred = np.zeros((N, N))
for f, lp, ls in LG:
    ia = np.empty((N, N), int); ib = np.empty((N, N), int)
    for u in range(N):
        for v in range(N): fa, fb = f((u, v)); ia[u, v] = fa % N; ib[u, v] = fb % N
    Pred += Q[ia, ib]
sk = np.sqrt(Pk)
out = dict(label='symmetry proved (a94_sym); sub-block fft2 numerics rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', N=N, A=A, n=n,
    n_orbits=len(orbits), orbit_size_hist={str(s): osz.count(s) for s in sorted(set(osz))}, torus_filled=int((cnt > 0).sum()), torus_total=N * N, boundary_max_disagreement=maxdis,
    E_spatial=Es, E_spectral=Ek, parseval_rel=abs(Es - Ek) / Es, max_odd_coeff_energy_rel=float(Pk[odd].max() / Pk.max()), rep_reduction_rel=float(np.abs(Pred - Pk).max() / Pk.max()),
    n_entries=n * n, n_reps=nrep, sum_k_Zhat_F_sub=float(sk.sum()), sum_k_k0sq_Zhat_F_sub=float((K0.astype(float) ** 2 * sk).sum()), sum_k_k1sq_Zhat_F_sub=float((K1.astype(float) ** 2 * sk).sum()),
    nyquist_band_rel=float(sk[np.abs(K0) >= 140].max() / sk.max()), decay={str(r): float(sk[(np.abs(K0) + np.abs(K1)) == r].max()) for r in (0, 2, 4, 8, 16, 32, 64, 96, 128, 152)},
    max_tau=float(tau.max()), sec_rows=t_rows, sec_fft_per_entry=t_fft,
    proj_full_direct_h=(m * (m + 1) / 2) * t_fft / 3600, proj_full_reps_h=(m * (m + 1) / 2 / 8) * t_fft / 3600, maxrss_MiB=rss(), wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a94_fft_pilot.json'), 'w'), indent=1); log('OUT', json.dumps(out))
