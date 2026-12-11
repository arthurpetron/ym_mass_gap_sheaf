"""A37 DERIVATIVE variant of texb22.py: the twisted pair factor phase e^{i t0 (2a - t)} is replaced by its exact t0-derivative i (2a - t) e^{i t0 (2a - t)}, so row 1 of the output is dT_ex/dt0 (T_ex is linear in Ptw; Herm commutes with d/dt0).  Row 0 (code model) is NOT differentiated and is ignored.
A23 copy of p2opp_gap_transfer_2026_12_05/texb.py for an OFF-CENTRE twist: t0 = pi/2 + TA, t1 = pi/2 + TB (env), output in env A18DATA.
Original doc: Charge-block assembly of the corrected (exact-compression) model T_ex = K^1/2 M_ex K^1/2, M_ex = sym(P f01 Pi f12 Pi f23 Pi f_tw P)
(intermediate cutoff S' on the two extended links, mgap.py order tw(3,0) -> f(2,3) -> f(1,2) -> f(0,1)), next to the code model T_t (blocks.py).
Each pair operator is restricted to the (Q_L, Q_R) sector in every intermediate space, so a block costs sparse x dense products only.
Writes T-blocks (float, complex128) to texb_SP{SP}.bin (raw complex128, rows t/ex, offsets in texb_SP{SP}_off.npy; NOT committed) and a json of checks.
NUMERIC (float).  Usage: texb.py [SP=4] [nblk_test]"""
import numpy as np, scipy.sparse as sp, sys, os, json, time, resource
HERE = os.environ['A18DATA']; TT = '/workspace/push_wt/computations/p2opp_tail_transport_2026_12_04'; TA = float(os.environ['TA']); TB = float(os.environ['TB'])
SP = int(sys.argv[1]) if len(sys.argv) > 1 else 4; NT = int(sys.argv[2]) if len(sys.argv) > 2 else 0
argv0 = sys.argv; sys.argv = [argv0[0], str(SP), '1']; cwd = os.getcwd(); os.chdir(TT)
_src = open('mgap.py').read().split('P = P2(S)')[0]; assert 't0 = t1 = np.pi / 2' in _src; _PH = 'np.exp(1j * t0 * (2 * a - t)) if tw'; assert _src.count(_PH) == 1; exec(_src.replace('t0 = t1 = np.pi / 2', 't0 = np.pi / 2 + TA; t1 = np.pi / 2 + TB').replace(_PH, 'np.exp(1j * t0 * (2 * a - t)) * (1j * (2 * a - t)) if tw')); os.chdir(cwd); sys.argv = argv0     # Ptw, P23, P12, P01, Mex, d, D, basis
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
import blocks as BL
idxS = basis(SP)[0]; qL = np.array([2 * a - s for s, a, b in idxS]); qR = np.array([2 * b - s for s, a, b in idxS])
assert BL.idx == idxS[:d], 'basis order'
def space(pat):
    dims = [D if p else d for p in pat]; n = int(np.prod(dims)); I = np.array(np.unravel_index(np.arange(n), dims))
    return dims, I, sum(qL[I[a]] for a in range(4)), sum(qR[I[a]] for a in range(4))
SPC = {k: space(p) for k, p in dict(V0=(0, 0, 0, 0), V1=(1, 0, 0, 1), V2=(1, 0, 1, 0), V3=(1, 1, 0, 0)).items()}
OPS = [('V0', 'V1', Ptw, (3, 0)), ('V1', 'V2', P23, (2, 3)), ('V2', 'V3', P12, (1, 2)), ('V3', 'V0', P01, (0, 1))]
def sector(name, key):
    dims, I, L, R = SPC[name]; return np.flatnonzero((L == key[0]) & (R == key[1]))
def restrict(Pm, si, so, ax, Ji, Jo):
    di, Ii = SPC[si][0], SPC[si][1][:, Ji]; do, Io = SPC[so][0], SPC[so][1][:, Jo]; p, q = ax; o = [a for a in range(4) if a not in ax]
    ci = Ii[p] * di[q] + Ii[q]; ro = Io[p] * do[q] + Io[q]
    gi = Ii[o[0]] * 1000 + Ii[o[1]]; go = Io[o[0]] * 1000 + Io[o[1]]
    R = []; C = []; V = []
    oi = np.argsort(gi, kind='stable'); oo = np.argsort(go, kind='stable')
    ui, si_ = np.unique(gi[oi], return_index=True); uo, so_ = np.unique(go[oo], return_index=True)
    ei = np.append(si_, len(oi)); eo = np.append(so_, len(oo)); mo = {g: k for k, g in enumerate(uo)}
    for k, g in enumerate(ui):
        if g not in mo: continue
        cols = oi[ei[k]:ei[k + 1]]; m = mo[g]; rows = oo[eo[m]:eo[m + 1]]
        Bk = Pm[np.ix_(ro[rows], ci[cols])]; r, c = np.nonzero(Bk)
        R.append(rows[r]); C.append(cols[c]); V.append(Bk[r, c])
    R, C, V = (np.concatenate(x) if x else np.zeros(0) for x in (R, C, V))
    return sp.csr_matrix((V, (R.astype(int), C.astype(int))), shape=(len(Jo), len(Ji)))
def Mex_block(key, chunk=128):
    J = {k: sector(k, key) for k in SPC}
    A = [restrict(Pm, si, so, ax, J[si], J[so]) for si, so, Pm, ax in OPS]
    n0 = len(J['V0']); M = np.zeros((n0, n0), complex); nnz = sum(a.nnz for a in A)
    for c0 in range(0, n0, chunk):
        X = A[0][:, c0:c0 + chunk].toarray(); X = A[1] @ X; X = A[2] @ X; M[:, c0:c0 + chunk] = A[3] @ X
    return J['V0'], M, nnz, [len(J[k]) for k in ('V1', 'V2', 'V3')]
if __name__ == '__main__':
    t0 = time.process_time(); A4 = BL.pair_mats((np.pi / 2 + TA, np.pi / 2 + TB)); keys = BL.keys
    assert all(np.array_equal(sector('V0', k), BL.BLK[k]) for k in keys)
    rng = np.random.default_rng(0); x = rng.normal(size=d ** 4) + 1j * rng.normal(size=d ** 4); y = Mex(x.reshape((d,) * 4)).ravel()
    order = sorted(keys, key=lambda k: -len(BL.BLK[k]))
    if NT: order = order[:NT]
    sizes = [len(BL.BLK[k]) for k in keys]; off = np.concatenate([[0], np.cumsum([s * s for s in sizes])])
    fn = os.path.join(HERE, f'texb_SP{SP}.bin'); tot = int(off[-1]); fh = open(fn, 'wb'); fh.truncate(2 * tot * 16)
    def put(row, b, A): fh.seek((row * tot + int(off[b])) * 16); fh.write(np.ascontiguousarray(A, np.complex128).tobytes())
    chk = dict(SP=SP, blocks=len(keys), max_block=max(sizes)); err = 0; herm = 0; lam = []; nn = 0
    for k in order:
        b = keys.index(k); I, M, nnz, ext = Mex_block(k); nn += nnz
        err = max(err, float(np.abs(M @ x[I] - y[I]).max()))           # vs dense mgap Mex (non-symmetrised)
        herm = max(herm, float(np.abs(M - M.conj().T).max()))
        Ms = 0.5 * (M + M.conj().T); kh = BL.kh[I]
        Tex = kh[:, None] * Ms * kh[None, :]; Tt = BL.Tblock(A4, I)
        put(0, b, Tt); put(1, b, Tex)
        lam.append((k, float(np.linalg.eigvalsh(Tt)[-1]), float(np.linalg.eigvalsh(Tex)[-1])))
        print(k, len(I), ext, 'nnz', nnz, 'cpu', round(time.process_time() - t0, 1), 'rss', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
    fh.close(); np.save(os.path.join(HERE, f'texb_SP{SP}_off.npy'), off)
    lt = max(l[1] for l in lam); le = max(l[2] for l in lam)
    chk.update(max_abs_err_vs_dense_Mex=err, max_y=float(np.abs(y).max()), max_herm_defect_unsym=herm, lam0_t=lt, lam0_ex=le, rel_dlam=(le - lt) / lt,
               nnz_total=nn, cpu_s=time.process_time() - t0, maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, complete=not NT)
    print(json.dumps(chk, indent=1)); json.dump(chk, open(os.path.join(HERE, f'texb_SP{SP}{"_test" if NT else ""}.json'), 'w'), indent=1)
