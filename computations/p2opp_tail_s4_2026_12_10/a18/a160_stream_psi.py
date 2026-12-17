"""A159 (a160_stream_psi.py): a130_stream_psi.py re-centred at the C1+ centre t+ = (3pi/4 + 3pi/128, pi/128) (same N = 18, R = pi/128, K = 20, 219 pairs, layout, fold, journal),
default A130_DIR = /tmp/ym35/a161 (C1+ accumulator scratch; /tmp/ym35/a130 is never written by this file); nothing else changed.  A130 docstring follows.
A130 (a130_stream_psi.py): resumable streaming U'(pi)-parity-split 2D torus-DFT accumulator for the 9 psi-modes of G'_poly(z, psi) on the A125 grid
(N, R) = (18, pi/128) around t* = (3pi/4 + pi/128, pi/128), K = 20 (219 pairs (k0, k1) in [0, 17]^2, k0 + k1 <= 20), A129 design.
Node evaluation = a129_dft2d_psi.py (one F_b(z) per node, 9 psi-samples psi_r = 2 pi r/9) with the K-real basis Q replaced by Q W, W = diag(W1, W2) the eigenbasis of the
real orthogonal involution U'(pi) (kop, K-blocks zero), so G' comes out directly in the parity basis.  Per sample: PP, MM (packed upper triangles) and PM (full) blocks.
psi-modes (order A0, cos2, cos4, sin2, sin4 | cos1, cos3, sin1, sin3): even modes kept on PP+MM, odd on PM (A129 parity theorem; the wrong-parity parts are measured = parity defect).
Accumulator acc.bin = [k][Lacc] float64, Lacc = 5 (PP+MM) + 4 PM = 16,959,980; acc[k] += (f/N^2)(cos th Re + sin th Im), th = 2 pi k.m_p/N, f = 2 (f = 1 self-conjugate),
summed over canonical nodes p <= conj(p) (A125 convention: the real part of fft2/N^2).  state.json: done_ranks (folded), staged (evaluated, mode file on disk), pending fold
(next_slab, journal_slab).  Fold is per element slab with a write-ahead journal of the NEW slab (idempotent replay), so a crash can neither drop nor double-count a node.
Stages: init | chunk r0 r1 | dupcheck r | verify (test only).  Env: A130_DIR (default /tmp/ym35/a130), A130_KLIST (test subset), A130_TESTENT=1, A130_CRASH=slab.
rigorous* (float64) downstream; U(1)-false.  Scratch only under A130_DIR (not committed)."""
import numpy as np, sys, os, json, math, time, resource, gc
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE)
AD = os.environ.get('A130_DIR', '/tmp/ym35/a161'); os.makedirs(AD, exist_ok=True); t00 = time.time(); PI = math.pi
d = 14; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444; NN = 18; R = PI / 128; TS = (3 * PI / 4 + 3 * PI / 128, PI / 128)
PSI = [2 * PI * r / 9 for r in range(9)]
MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']; NEV = 5
def cw_row(nm):
    if nm == 'A0': return [1 / 9] * 9
    m = int(nm[-1]); f = math.cos if nm.startswith('cos') else math.sin; return [2 / 9 * f(m * q) for q in PSI]
CW = np.array([cw_row(nm) for nm in MO])
def cj(p): m0, m1 = divmod(p, NN); return ((-m0) % NN) * NN + (-m1) % NN
CAN = [p for p in range(NN * NN) if p <= cj(p)]; assert len(CAN) == 164
KALL = [(a, b) for a in range(NN) for b in range(NN) if a + b <= 20]; assert len(KALL) == 219
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def tmpfree(): s = os.statvfs(AD); return s.f_bavail * s.f_frsize / 1e9
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
SF = f'{AD}/state.json'
def lst(): return json.load(open(SF))
def sst(st): json.dump(st, open(SF + '.tmp', 'w')); os.replace(SF + '.tmp', SF)
stage = argv[1]
if stage == 'init':
    if os.path.exists(SF): sys.exit('state.json exists: refusing to re-initialise live accumulators')
    from a114_lib import kop, u_left
    u, fi = u_left(PI); U, kb = kop(u); del u; gc.collect()
    from common25 import npl
    w1, W1 = np.linalg.eigh(U[:npl, :npl]); w2, W2 = np.linalg.eigh(U[npl:, npl:])
    W = np.zeros((n, n)); W[:npl, :npl] = W1; W[npl:, npl:] = W2; ev = np.concatenate([w1, w2]); del W1, W2
    info = dict(fit=fi, K_offblock=kb, U_orth=float(np.abs(U @ U.T - np.eye(n)).max()), U_invol=float(np.abs(U @ U - np.eye(n)).max()),
                eig_dev=float(np.abs(np.abs(ev) - 1).max()), W_orth=float(np.abs(W.T @ W - np.eye(n)).max()))
    D_ = W.T @ U @ W; info['WtUW_diag_defect'] = float(np.abs(D_ - np.diag(np.sign(ev))).max()); del D_, U
    W.tofile(f'{AD}/W.bin'); np.save(f'{AD}/ev.npy', np.sign(ev))
    ip = np.where(ev > 0)[0]; im = np.where(ev < 0)[0]; npp, nmm = len(ip), len(im)
    kl = json.loads(os.environ['A130_KLIST']) if 'A130_KLIST' in os.environ else KALL
    Ld = npp * (npp + 1) // 2 + nmm * (nmm + 1) // 2; Lpm = npp * nmm; Lacc = NEV * Ld + (9 - NEV) * Lpm
    with open(f'{AD}/acc.bin', 'wb') as f: f.truncate(0)
    fd = os.open(f'{AD}/acc.bin', os.O_RDWR); os.posix_fallocate(fd, 0, len(kl) * Lacc * 8); os.close(fd)
    st = dict(N=NN, R=R, klist=[list(k) for k in kl], n_plus=npp, n_minus=nmm, Ld=Ld, Lpm=Lpm, Lacc=Lacc, acc_bytes=len(kl) * Lacc * 8, done_ranks=[], staged={}, pending=None, chunks=[], init=info)
    sst(st); log('INIT', json.dumps({k: v for k, v in st.items() if k not in ('klist',)}), 'tmpfree_GB', round(tmpfree(), 2)); sys.exit()
st = lst(); KL = [tuple(k) for k in st['klist']]; NK = len(KL); Ld, Lpm, Lacc = st['Ld'], st['Lpm'], st['Lacc']
SLAB = 65536; NSL = (Lacc + SLAB - 1) // SLAB
def mfile(r): return f'{AD}/modes_{r}.bin'
def fold(ranks, crash=None):
    st = lst(); done = set(st['done_ranks'])
    assert not (set(ranks) & done), f'refusing to fold already-folded ranks {sorted(set(ranks) & done)}'
    assert all(str(r) in st['staged'] for r in ranks), 'fold of unstaged rank'
    if st['pending'] is None: st['pending'] = dict(ranks=list(ranks), next_slab=0, journal_slab=None); sst(st)
    pd = st['pending']; assert sorted(pd['ranks']) == sorted(ranks), ('a different fold is pending', pd['ranks'])
    Cc = np.zeros((NK, len(ranks))); Cs = np.zeros((NK, len(ranks)))
    for i, r in enumerate(ranks):
        p = CAN[r]; m0, m1 = divmod(p, NN); f = 1.0 if cj(p) == p else 2.0
        for kk, (k0, k1) in enumerate(KL): th = 2 * PI * (k0 * m0 + k1 * m1) / NN; Cc[kk, i] = f / NN ** 2 * math.cos(th); Cs[kk, i] = f / NN ** 2 * math.sin(th)
    fd = os.open(f'{AD}/acc.bin', os.O_RDWR); JF = f'{AD}/journal.bin'
    def wslab(s, A):
        e0 = s * SLAB
        for kk in range(NK): os.pwrite(fd, np.ascontiguousarray(A[kk]).tobytes(), (kk * Lacc + e0) * 8)
    if pd['journal_slab'] is not None:   # replay the journaled (already-summed) slab: idempotent
        s = pd['journal_slab']; e1 = min(Lacc, (s + 1) * SLAB); A = np.fromfile(JF).reshape(NK, e1 - s * SLAB); wslab(s, A); del A
        pd['next_slab'] = s + 1; pd['journal_slab'] = None; pd['replayed'] = pd.get('replayed', 0) + 1; sst(st); log('journal replayed slab', s)
    tf = time.time()
    for s in range(pd['next_slab'], NSL):
        e0 = s * SLAB; e1 = min(Lacc, e0 + SLAB); L = e1 - e0
        Re = np.stack([np.fromfile(mfile(r), count=L, offset=e0 * 8) for r in ranks]); Im = np.stack([np.fromfile(mfile(r), count=L, offset=(Lacc + e0) * 8) for r in ranks])
        A = np.stack([np.frombuffer(os.pread(fd, L * 8, (kk * Lacc + e0) * 8), dtype=np.float64) for kk in range(NK)])
        A += Cc @ Re + Cs @ Im; del Re, Im
        with open(JF + '.tmp', 'wb') as f: f.write(np.ascontiguousarray(A).tobytes())
        os.replace(JF + '.tmp', JF); pd['journal_slab'] = s; sst(st)
        if crash is not None and s == crash:
            for kk in range(NK // 2): os.pwrite(fd, np.ascontiguousarray(A[kk]).tobytes(), (kk * Lacc + e0) * 8)
            log('INJECTED CRASH after journaling slab', s, 'and writing', NK // 2, 'of', NK, 'k-rows'); os._exit(3)
        wslab(s, A); del A; pd['next_slab'] = s + 1; pd['journal_slab'] = None; sst(st)
    os.close(fd)
    st['done_ranks'] = sorted(done | set(ranks)); st['pending'] = None
    for r in ranks: st['staged'].pop(str(r))
    sst(st)
    for r in ranks: os.remove(mfile(r))
    if os.path.exists(JF): os.remove(JF)
    return time.time() - tf
if stage == 'dupcheck':
    r = int(argv[2])
    try: fold([r]); out = dict(rank=r, refused=False)
    except AssertionError as e: out = dict(rank=r, refused=True, msg=str(e))
    out['done_ranks'] = lst()['done_ranks']; json.dump(out, open(f'{AD}/dupcheck.json', 'w')); log('DUPCHECK', json.dumps(out)); sys.exit()
npp, nmm = st['n_plus'], st['n_minus']; ev = np.load(f'{AD}/ev.npy'); IP = np.where(ev > 0)[0]; IM = np.where(ev < 0)[0]
LPP = npp * (npp + 1) // 2; Ls = Ld + Lpm
ENT = None
if os.environ.get('A130_TESTENT') or stage == 'verify':
    rg = np.random.default_rng(130); ENT = (np.concatenate([rg.integers(0, n, 3000), np.arange(0, n, 14)]), np.concatenate([rg.integers(0, n, 3000), np.arange(0, n, 14)]))
if stage == 'verify':
    # independent check: direct psi-mode + DFT on raw full-matrix entries (parity basis), mapped into the accumulator by an explicit packing formula
    pos = {int(a): (1, i) for i, a in enumerate(IP)}; pos.update({int(a): (-1, i) for i, a in enumerate(IM)})
    def packed(i, j, m): i, j = min(i, j), max(i, j); return i * m - i * (i - 1) // 2 + (j - i)
    done = st['done_ranks']; dir_ = np.zeros((NK, 9, len(ENT[0])))
    for r in done:
        X = np.load(f'{AD}/ent_{r}.npy'); Mo = np.einsum('jr,rce->jce', CW, X); p = CAN[r]; m0, m1 = divmod(p, NN); f = 1.0 if cj(p) == p else 2.0
        for kk, (k0, k1) in enumerate(KL): th = 2 * PI * (k0 * m0 + k1 * m1) / NN; dir_[kk] += f / NN ** 2 * (math.cos(th) * Mo[:, 0] + math.sin(th) * Mo[:, 1])
    fd = os.open(f'{AD}/acc.bin', os.O_RDONLY); err = 0.0; ref = 0.0; wrong = 0.0; nchk = 0
    for e, (a, b) in enumerate(zip(*ENT)):
        (sa, ia), (sb, ib) = pos[int(a)], pos[int(b)]
        if sa == sb: off = packed(ia, ib, npp) if sa > 0 else LPP + packed(ia, ib, nmm); js = range(NEV); jw = range(NEV, 9)
        else:
            if sa < 0: ia, ib = ib, ia
            off = ia * nmm + ib; js = range(NEV, 9); jw = range(NEV)
        for j in js:
            base = j * Ld + off if j < NEV else NEV * Ld + (j - NEV) * Lpm + off
            for kk in range(NK):
                v = np.frombuffer(os.pread(fd, 8, (kk * Lacc + base) * 8), dtype=np.float64)[0]
                err = max(err, abs(v - dir_[kk, j, e])); ref = max(ref, abs(dir_[kk, j, e])); nchk += 1
        for j in jw: wrong = max(wrong, float(np.abs(dir_[:, j, e]).max()))
    out = dict(stream_vs_direct_maxabs=err, direct_absmax=ref, rel=err / ref, n_checked=nchk, wrong_parity_direct_maxabs=wrong, folded_ranks=done, klist=KL)
    json.dump(out, open(f'{AD}/verify.json', 'w')); log('VERIFY', json.dumps(out)); sys.exit()
assert stage == 'chunk'; r0, r1 = int(argv[2]), int(argv[3]); CRASH = int(os.environ['A130_CRASH']) if 'A130_CRASH' in os.environ else None
tc = time.time(); tf0 = tmpfree(); m_start = mem()
if st['pending'] is not None:
    log('resuming pending fold', st['pending']); ft = fold(st['pending']['ranks'], crash=None); st = lst(); log('pending fold finished', round(ft, 1), 's')
done = set(st['done_ranks']); todo = [r for r in range(r0, r1) if r not in done and str(r) not in st['staged']]
log('chunk', r0, r1, 'todo', todo, 'already done', sorted(done & set(range(r0, r1))), 'staged', sorted(st['staged']))
POINTS = {}
for p in range(NN * NN):
    m0, m1 = divmod(p, NN); POINTS[p] = (TS[0] + R * np.exp(2j * PI * m0 / NN), TS[1] + R * np.exp(2j * PI * m1 / NN))
half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_'))
assert len(half) == 43 and (0, 0) in half
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]).astype(np.int64)
def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
SC = f'{AD}/A'; os.makedirs(SC, exist_ok=True)
def pass1(pts):
    Ph = np.array([[np.exp(1j * (k[0] * POINTS[p][0] + k[1] * POINTS[p][1])) for k in half] for p in pts])
    fo = [open(f'{SC}/A{p}.bin', 'wb') for p in pts]
    for key, m in zip(keys, sizes):
        hh = max(8, int(60e6 / (43 * m * 16)))
        for a0 in range(0, m, hh):
            a1 = min(m, a0 + hh); X = np.empty((43, (a1 - a0) * m), complex)
            for q, k in enumerate(half): X[q] = np.fromfile(cf(key, k), dtype=np.complex128, count=(a1 - a0) * m, offset=a0 * m * 16)
            Y = Ph @ X; del X
            for i, f in enumerate(fo): f.write(Y[i].tobytes())
            del Y
    for f in fo: f.close()
import scipy.sparse as sp, scipy.linalg as sl
from common18 import Data
S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0'])
Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = Z['Pi1']; npl = Z['Q0'].shape[1] + Z['Q1'].shape[1]; del Z
W = np.fromfile(f'{AD}/W.bin').reshape(n, n); Qw = Q @ W
if not ENT: del Q, W
gc.collect()
class _D(Data):
    def __init__(self): self.Pi1 = Pi1
dd = _D(); rem = [a_ for a_ in range(4) if a_ != S0i]
def ph(p): return phis_q(np.array([math.sin(p), 0, math.cos(p), 0]))[0]
def ldA(i, b): return np.fromfile(f'{SC}/A{i}.bin', dtype=np.complex128, count=sizes[b] ** 2, offset=int(off[b]) * 16).reshape(sizes[b], sizes[b])
def T_of(i, b):
    key = keys[b]; T0 = np.fromfile(cf(key, (0, 0)), dtype=np.complex128).reshape(sizes[b], sizes[b])
    T = ldA(i, b); T += ldA(cj(i), b).conj().T; T -= T0.conj().T; return T
def pw7(T): T2 = T @ T; T4 = T2 @ T2; T6 = T4 @ T2; del T2, T4; return T6 @ T
FF = f'{AD}/F.bin'
def fstage(i):
    b0 = keys.index((0, 0)); T = T_of(i, b0); w, vl, vr = sl.eig(T, left=True, right=True); j0 = int(np.argmax(w.real)); lam0 = w[j0]
    oth = np.delete(w, j0); v = vr[:, j0]; u = vl[:, j0]; P0 = np.outer(v, u.conj()) / (u.conj() @ v); del vl, vr
    s0 = lam0 ** 7; per = dict(lam0=[lam0.real, lam0.imag], gap_to_rest=float(np.min(np.abs(oth - lam0))), max_abs_other=float(np.max(np.abs(oth))), resid=float(np.linalg.norm(T @ v - lam0 * v)))
    per['proj_idem_err'] = float(np.abs(P0 @ P0 - P0).max()); per['commute_err'] = float(np.abs(T @ P0 - P0 @ T).max())
    F0 = (c + 1) * P0 - pw7(T) / s0; del T, P0
    with open(FF, 'wb') as fo:
        for b, key in enumerate(keys):
            F = F0 if b == b0 else -pw7(T_of(i, b)) / s0
            fo.write(np.ascontiguousarray(F).tobytes()); del F
    del F0; gc.collect(); return per
def gpsi(psi, QQ):
    p_ = ph(psi); M = np.zeros((n, n), complex)
    for b, key in enumerate(keys):
        F = np.fromfile(FF, dtype=np.complex128, count=sizes[b] ** 2, offset=int(off[b]) * 16).reshape(sizes[b], sizes[b])
        I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I] * p_[ix[S0i]]
        u_, inv = np.unique(row, return_inverse=True); Sr = sp.csr_matrix((y, (inv, np.arange(len(I)))), shape=(len(u_), len(I)))
        Wm = Sr @ F; del F; Mr_ = (Sr @ (Wm.conj().T)).conj().T; del Wm
        M[np.ix_(u_, u_)] += Mr_; del Mr_
    M[np.diag_indices(n)] -= tau / n
    Pr = dd.PVfull(np.ascontiguousarray(M.real)); A = QQ.T @ (Pr @ QQ); del Pr
    Pi = dd.PVfull(np.ascontiguousarray(M.imag)); del M; B = QQ.T @ (Pi @ QQ); del Pi; gc.collect()
    Gr = np.empty((n, n)); Gi = np.empty((n, n))
    Gr[:npl, :npl] = A[:npl, :npl]; Gr[npl:, npl:] = A[npl:, npl:]; Gr[:npl, npl:] = -B[:npl, npl:]; Gr[npl:, :npl] = B[npl:, :npl]
    Gi[:npl, :npl] = B[:npl, :npl]; Gi[npl:, npl:] = B[npl:, npl:]; Gi[:npl, npl:] = A[:npl, npl:]; Gi[npl:, :npl] = -A[npl:, :npl]; del A, B
    return 0.5 * (Gr + Gr.T), 0.5 * (Gi + Gi.T)
TPP = np.triu_indices(npp); TMM = np.triu_indices(nmm)
def split(G): return np.concatenate([G[np.ix_(IP, IP)][TPP], G[np.ix_(IM, IM)][TMM], G[np.ix_(IP, IM)].ravel()])
def node(r):
    tn = time.time(); p = CAN[r]; per = fstage(p); tF = time.time() - tn; ent = np.zeros((9, 2, len(ENT[0]))) if ENT else None; extra = {}
    with open(f'{AD}/S.bin', 'wb') as fs:
        for k_, q in enumerate(PSI):
            Gr, Gi = gpsi(q, Qw)
            if ENT: ent[k_, 0] = Gr[ENT]; ent[k_, 1] = Gi[ENT]
            if ENT and k_ == 0 and 'rot' not in extra:
                Hr, Hi = gpsi(q, Q); extra['rot_vs_Qw'] = float(max(np.abs(W.T @ Hr @ W - Gr).max(), np.abs(W.T @ Hi @ W - Gi).max())); extra['rot_ref'] = float(np.abs(Gr).max()); del Hr, Hi
            fs.write(split(Gr).tobytes()); fs.write(split(Gi).tobytes()); del Gr, Gi; gc.collect()
    os.remove(FF); tS = time.time() - tn - tF
    if ENT: np.save(f'{AD}/ent_{r}.npy', ent)
    # psi-modes, slab-wise, + parity defect
    mf = mfile(r); fdm = os.open(mf + '.tmp', os.O_RDWR | os.O_CREAT | os.O_TRUNC); os.ftruncate(fdm, 2 * Lacc * 8)
    rightsq = np.zeros(9); wrongsq = np.zeros(9); wrongmax = 0.0; SS = 1 << 18
    for ri in range(2):
        for a0 in range(0, Ls, SS):
            a1 = min(Ls, a0 + SS); X = np.stack([np.fromfile(f'{AD}/S.bin', count=a1 - a0, offset=((2 * k_ + ri) * Ls + a0) * 8) for k_ in range(9)]); Mo = CW @ X; del X
            for seg0, seg1, diag in ((a0, min(a1, Ld), True), (max(a0, Ld), a1, False)):
                if seg1 <= seg0: continue
                Y = Mo[:, seg0 - a0:seg1 - a0]; sq = (Y ** 2).sum(1)
                good = range(NEV) if diag else range(NEV, 9); bad = range(NEV, 9) if diag else range(NEV)
                for j in good:
                    rightsq[j] += sq[j]; base = j * Ld + seg0 if diag else NEV * Ld + (j - NEV) * Lpm + (seg0 - Ld)
                    os.pwrite(fdm, np.ascontiguousarray(Y[j]).tobytes(), (ri * Lacc + base) * 8)
                for j in bad: wrongsq[j] += sq[j]; wrongmax = max(wrongmax, float(np.abs(Y[j]).max()))
            del Mo
    os.fsync(fdm); os.close(fdm); os.replace(mf + '.tmp', mf); os.remove(f'{AD}/S.bin')
    lam = per['lam0']; info = dict(rank=r, p=p, m=list(divmod(p, NN)), perron=per, re_lam0=lam[0], abs_im_lam0=abs(lam[1]),
        parity_defect_abs=float(np.sqrt(wrongsq.max())), parity_defect_rel=float(np.max(np.sqrt(wrongsq) / np.sqrt(np.maximum(rightsq, 1e-300)))), parity_defect_entry_max=wrongmax,
        mode_fro=dict(zip(MO, np.sqrt(rightsq).tolist())), fstage_s=tF, psi9_s=tS, wall_s=time.time() - tn, **extra)
    return info
if todo:
    pts = sorted(set(CAN[r] for r in todo) | set(cj(CAN[r]) for r in todo)); tp = time.time(); pass1(pts); tp = time.time() - tp; log('pass1', len(pts), 'points', round(tp, 1), 's')
    for r in todo:
        info = node(r); info['pass1_share_s'] = tp / len(todo)
        for q in {CAN[r], cj(CAN[r])}: os.remove(f'{SC}/A{q}.bin')
        st = lst(); st['staged'][str(r)] = info; sst(st); open(f'{AD}/nodes.jsonl', 'a').write(json.dumps(info) + '\n'); log('node', json.dumps(info))
st = lst(); ranks = sorted(int(r) for r in st['staged'] if r0 <= int(r) < r1)
ft = fold(ranks, crash=CRASH) if ranks else 0.0
st = lst(); ch = dict(r0=r0, r1=r1, folded=ranks, fold_s=ft, wall_s=time.time() - tc, tmpfree_GB_start=tf0, tmpfree_GB_end=tmpfree(), memavail_start=m_start, memavail_end=mem(), maxrss_MiB=rss(), n_done=len(st['done_ranks']))
st['chunks'].append(ch); sst(st); open(f'{AD}/chunks.jsonl', 'a').write(json.dumps(ch) + '\n'); log('CHUNK', json.dumps(ch))
