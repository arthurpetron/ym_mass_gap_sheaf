"""A95 stage 1: rerun the A94b orbit-reduced chunked fft2 of Z00 but STORE the entry-orbit-representative Fourier values at all modes |k|_1 <= KST (k0+k1 even),
plus the entry -> (rep, g) maps, so that full Zhat_k (1468 x 1468) can be assembled by the proved symmetry Zhat_(f k)[pl a, pl b] = sg_a sg_b Zhat_k[a,b]. U(1)-false, rigorous* (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_bands import *
import scipy.fft as sfft
KST = int(os.environ.get('KST', '32')); OUT = '/tmp/ym35/a95/reps'; os.makedirs(OUT, exist_ok=True); t00 = time.time()
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
MODES = modes_upto(KST); nM = len(MODES); mi0 = np.array([k[0] % N for k in MODES]); mi1 = np.array([k[1] % N for k in MODES]); log('bands', nbands, 'modes', nM)
json.dump(dict(KST=KST, modes=MODES), open('/tmp/ym35/a95/modes.json', 'w'))
S = np.load(OUT94 + '/S.npy')
fj = [np.array([f((a, b)) for a, b in ALL]) for f, pl, sg in GD]
TGT = [[((fj[g][:, 0] + sh) % N, (fj[g][:, 1] + sh) % N) for sh in (0, N // 2)] for g in range(len(GD))]
tfft = 0.0; nrep_tot = 0
for A in range(nbands):
    VA = None
    for B in range(A, nbands):
        fn = f'{OUT}/pair_{A}_{B}.npz'
        if os.path.exists(fn): continue
        if VA is None: VA = loadb(A)
        invA, sgA = LM[A]; VB = VA if B == A else loadb(B); invB, sgB = LM[B]
        ZAB = np.matmul(VA * S[:, None, :], VB.conj().transpose(0, 2, 1))
        nA, nB = ZAB.shape[1], ZAB.shape[2]; done = np.zeros((nA, nB), bool); idxm = np.full((nA, nB), -1, np.int32); gm = np.full((nA, nB), -1, np.int8); reps = []; FA_ = FWD[A]; FB_ = FWD[B]
        for a in range(nA):
            for b in range(nB):
                if done[a, b]: continue
                r = len(reps); reps.append((a, b))
                for g in range(len(GD)):
                    im = (FA_[g][a], FB_[g][b])
                    if not done[im]: idxm[im] = r; gm[im] = g
                    done[im] = True
        assert (idxm >= 0).all()
        ra = np.array([x for x, y in reps]); rb = np.array([y for x, y in reps]); nrep_tot += len(reps)
        VAL = np.empty((len(reps), nM), complex)
        for c0 in range(0, len(reps), 64):
            sa = ra[c0:c0 + 64]; sb = rb[c0:c0 + 64]; X = np.empty((len(sa), N, N), complex)
            for g in range(len(GD)):
                a0 = invA[g][sa]; b0 = invB[g][sb]; vals = (ZAB[:, a0, b0] * (sgA[g][a0] * sgB[g][b0])[None, :]).T
                for ta, tb in TGT[g]: X[:, ta, tb] = vals
            t = time.time(); Fh = sfft.fft2(X, axes=(1, 2), workers=1) / N ** 2; tfft += time.time() - t
            VAL[c0:c0 + 64] = Fh[:, mi0, mi1]; del X, Fh
        np.savez(fn + '.tmp.npz', VAL=VAL, ra=ra, rb=rb, idxm=idxm, gm=gm); os.replace(fn + '.tmp.npz', fn); del ZAB
    log('BAND', A, '/', nbands, 'reps', nrep_tot, 'fft_s', round(tfft, 1))
log('DONE stage1')
