"""Streamed k=3 family certificate: link S0 on the slice (gauge-fixed at phi=0, covers every phase), the other three links free.
Subcommands (each a separate capped run; all state on disk in results/k3/<tag>/):
  G      a b S0                 -> X (2744 x m) contracted mode vectors, sig, tail          [needs Kern]
  build  tag c                  -> A (csc, int32) + objective + trace, streamed over moment columns
  solve  tag eps tlim           -> SCS indirect, warm start from checkpoint, writes checkpoint
  verify tag c                  -> rigorous* check (project dual onto V_F^perp, residual, blockwise lambda_min + Weyl)
NUMERIC solve; verify is the rigorous step (s<=2 float model)."""
import numpy as np, scipy.sparse as sp, sys, os, time, json, resource
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
def res(tag):
    mem = int([l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]) / 2 ** 20
    print(f'  [{tag}] cpu {time.process_time():.0f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB MemAvail {mem:.1f}GiB', flush=True)
cmd = sys.argv[1]
def D(tag): d = os.path.join(H, 'results', 'k3', tag); os.makedirs(d, exist_ok=True); return d
def structure():
    from elimk import single_Y, Q1
    Ys, dl, conj = single_Y(); k = 3
    Qf = np.zeros(1, int)
    for _ in range(k): Qf = (Qf[:, None] + Q1[None, :]).ravel()
    blocks = [np.flatnonzero(Qf == q) for q in sorted(set(Qf))]
    n = len(Qf); pos = np.empty(n, np.int64); bid = np.empty(n, np.int64)
    for b, I in enumerate(blocks): pos[I] = np.arange(len(I)); bid[I] = b
    nbs = np.array([len(I) for I in blocks]); offs = np.cumsum([0] + [(2 * b) * (2 * b + 1) // 2 for b in nbs])
    M = np.array(np.meshgrid(*[np.arange(55)] * k, indexing='ij')).reshape(k, -1).T; M = M[dl[M].sum(1) == 0]
    cj = np.array([c[0] for c in conj]); sg = np.array([c[1] for c in conj])
    kM = np.ravel_multi_index(M.T, (55,) * k); kC = np.ravel_multi_index(cj[M].T, (55,) * k)
    keep = kM <= kC; M = M[keep]; selfc = (kM == kC)[keep]; sgn = np.prod(sg[M], 1)
    Yd = [Y.tocsr() for Y in Ys]
    return dict(Ys=Yd, blocks=blocks, pos=pos, bid=bid, nbs=nbs, offs=offs, M=M, selfc=selfc, sgn=sgn, n=n)
def columns(st):
    """generator of (i, j, z) Hermitian moment matrices in a fixed deterministic order."""
    Ys = st['Ys']
    for Mi, sc, s_ in zip(st['M'], st['selfc'], st['sgn']):
        X = sp.kron(sp.kron(Ys[Mi[0]], Ys[Mi[1]], format='csr'), Ys[Mi[2]], format='coo')
        if sc: mats = [(X.row, X.col, X.data.astype(complex) * (1 if s_ == 1 else 1j))]
        else:
            Z = (X + X.T).tocoo(); W = (1j * (X - X.T)).tocoo(); mats = [(Z.row, Z.col, Z.data.astype(complex)), (W.row, W.col, W.data)]
        for i, j, z in mats:
            nz = np.abs(z) > 1e-15
            if nz.any(): yield i[nz], j[nz], z[nz]
def gentries(Xc, sigc, i, j):
    """G[j, i] for G = sum_k sigc_k x_k x_k^* (vectorised over entries)."""
    return np.einsum('ek,k,ek->e', Xc[j], sigc, Xc[i].conj())
if cmd == 'G':
    a, b, S0 = float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); tag = sys.argv[5]
    from famsdp import Kern, mode_tensor, phis_q, slice_q
    th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2
    Wt = np.tensordot(W, phis_q(slice_q(0.0))[0], axes=([S0], [0])); X = Wt.reshape(-1, Wt.shape[-1])
    np.savez(os.path.join(D(tag), 'X.npz'), X=X, sig=sig, tail=tail, th=th, S0=S0); print('saved X', X.shape, 'tail', tail); res('G')
elif cmd == 'build':
    tag, c = sys.argv[2], float(sys.argv[3]); d = D(tag); Z = np.load(os.path.join(d, 'X.npz')); X = Z['X']; sig = Z['sig']; tail = float(Z['tail'])
    sigc = np.where(sig > 0, c, sig)          # G_c = c x0 x0^* - sum sigma_k x_k x_k^* (sig = (1,-s1,-s2,...) from mode_tensor(K,1))
    st = structure(); n = st['n']; pos, bid, nbs, offs = st['pos'], st['bid'], st['nbs'], st['offs']; res('struct')
    Rl, Cl, Vl = [], [], []; obj = []; trace = []; ci = 0; t = time.time()
    for i, j, z in columns(st):
        g = gentries(X, sigc, i, j); obj.append(np.real(np.sum(g * z)) - tail / n * np.real(z[i == j].sum()))
        trace.append(np.real(z[i == j].sum()))
        b = bid[i]; nb = nbs[b]; pi, pj = pos[i], pos[j]
        rr = np.concatenate([pi, pi + nb, pi, pi + nb]); cc = np.concatenate([pj, pj + nb, pj + nb, pj])
        vv = np.concatenate([z.real, z.real, -z.imag, z.imag]); bb = np.tile(b, 4); NB = 2 * np.tile(nb, 4)
        mk = (rr >= cc) & (vv != 0); rr, cc, vv, bb, NB = rr[mk], cc[mk], vv[mk], bb[mk], NB[mk]
        vv = np.where(rr == cc, vv, vv * np.sqrt(2)); li = offs[bb] + cc * NB - cc * (cc - 1) // 2 + (rr - cc)
        Rl.append(li.astype(np.int32)); Cl.append(np.full(len(li), ci, np.int32)); Vl.append(-vv); ci += 1
        if ci % 5000 == 0: print('cols', ci, time.time() - t, flush=True); res('b')
    L = int(offs[-1]); R = np.concatenate(Rl); del Rl; C = np.concatenate(Cl); del Cl; V = np.concatenate(Vl); del Vl
    A = sp.csc_matrix((V, (R, C)), shape=(L, ci)); del R, C, V; A.sum_duplicates()
    sp.save_npz(os.path.join(d, 'A.npz'), A, compressed=False)
    np.savez(os.path.join(d, 'lin.npz'), obj=np.array(obj), trace=np.array(trace), cones=2 * nbs, c=c, n=n)
    print('built m', ci, 'L', L, 'nnz', A.nnz, 'secs', time.time() - t); res('build')
elif cmd == 'solve':
    tag, eps, tlim = sys.argv[2], float(sys.argv[3]), float(sys.argv[4]); d = D(tag)
    sys.path.append('/workspace/p2opp_pylib'); import scs
    A = sp.load_npz(os.path.join(d, 'A.npz')).tocsc(); Ln = np.load(os.path.join(d, 'lin.npz')); n = int(Ln['n'])
    A = sp.vstack([sp.csr_matrix((Ln['trace'] / n)[None, :]), A], format='csc'); A.sort_indices()
    IT = np.int64 if os.environ.get('IDX64', '1') == '1' else np.int32
    A = sp.csc_matrix((A.data, A.indices.astype(IT), A.indptr.astype(IT)), shape=A.shape); A.has_sorted_indices = True
    import gc; gc.collect(); b = np.zeros(A.shape[0]); b[0] = 1; res('load')
    print([l.strip() for l in open('/proc/self/status') if l.startswith(('VmPeak', 'VmSize'))], flush=True)
    solver = scs.SCS(dict(A=A, b=b, c=Ln['obj']), dict(z=1, s=[int(x) for x in Ln['cones']]), eps_abs=eps, eps_rel=eps, verbose=True,
                     max_iters=100000, time_limit_secs=tlim, linear_solver=scs.LinearSolver.CPU_INDIRECT, acceleration_lookback=int(os.environ.get("LOOKBACK", "0")), normalize=os.environ.get("NORMALIZE", "1") == "1")
    ck = os.path.join(d, 'ckpt.npz'); t = time.time()
    if os.path.exists(ck): w = np.load(ck); sol = solver.solve(warm_start=True, x=w['x'], y=w['y'], s=w['s'])
    else: sol = solver.solve()
    np.savez(ck + '.tmp.npz', x=sol['x'], y=sol['y'], s=sol['s']); os.replace(ck + '.tmp.npz', ck)
    log = dict(time=time.strftime('%F %T'), status=sol['info']['status'], pobj=sol['info']['pobj'], dobj=sol['info']['dobj'], iters=sol['info']['iter'],
               res_pri=sol['info']['res_pri'], res_dual=sol['info']['res_dual'], gap=sol['info']['gap'], secs=time.time() - t)
    open(os.path.join(d, 'solve_log.jsonl'), 'a').write(json.dumps(log) + '\n'); print(log); res('solve')
elif cmd == 'verify':
    tag = sys.argv[2]; d = D(tag); Z = np.load(os.path.join(d, 'X.npz')); X = Z['X']; sig = Z['sig']; tail = float(Z['tail'])
    Ln = np.load(os.path.join(d, 'lin.npz')); c = float(Ln['c']); n = int(Ln['n']); sigc = np.where(sig > 0, c, sig)
    st = structure(); blocks, pos, bid, offs = st['blocks'], st['pos'], st['bid'], st['offs']
    y = np.load(os.path.join(d, 'ckpt.npz'))['y']; y0 = y[0]; yv = y[1:]
    Gb = []; Sb = []
    for bI, I in enumerate(blocks):
        Xi = X[I]; Gb.append(np.einsum('ik,k,jk->ij', Xi, sigc, Xi.conj()) - tail / n * np.eye(len(I)))
        nb = len(I); N = 2 * nb; v = yv[offs[bI]:offs[bI + 1]]; Mr = np.zeros((N, N)); li = 0
        for cc in range(N): ln = N - cc; Mr[cc:, cc] = v[li:li + ln]; li += ln
        Mr = Mr / np.sqrt(2); Mr[np.diag_indices(N)] *= np.sqrt(2); Mr = Mr + np.tril(Mr, -1).T
        Sb.append((Mr[:nb, :nb] + Mr[nb:, nb:]) + 1j * (Mr[nb:, :nb] - Mr[:nb, nb:]))
    del yv; res('blocks')
    R = [Sb[b] - Gb[b] - y0 * np.eye(len(I)) / n for b, I in enumerate(blocks)]; del Sb
    def project(Rb):
        """coefficients of the trace-orthogonal projection of block-diag Hermitian Rb onto the moment span (normal equations, sparse)."""
        from scipy.sparse.linalg import cg, spsolve
        rows = []; cols = []; vals = []; rhs = []; ci = 0; keys = []
        for i, j, z in columns(st):
            rhs.append(np.real(np.sum(np.conj(z) * np.array([Rb[bid[a]][pos[a], pos[b_]] for a, b_ in zip(i, j)]) if False else
                       np.sum(np.conj(z) * Rb_entries(Rb, i, j)))))
            keys.append(i.astype(np.int64) * n + j); vals.append(z); ci += 1
        allk = np.unique(np.concatenate(keys)); Vr = []; Vc_ = []; Vv = []
        for c_, (k_, z) in enumerate(zip(keys, vals)): Vr.append(np.searchsorted(allk, k_)); Vc_.append(np.full(len(k_), c_)); Vv.append(z)
        Vm = sp.csc_matrix((np.concatenate(Vv), (np.concatenate(Vr), np.concatenate(Vc_))), shape=(len(allk), ci)); del Vr, Vc_, Vv, keys, vals
        Gm = (Vm.conj().T @ Vm).real.tocsc(); coef = spsolve(Gm, np.array(rhs))
        return allk, Vm @ coef
    def Rb_entries(Rb, i, j):
        out = np.zeros(len(i), complex); bi = bid[i]
        for b in np.unique(bi):
            m_ = bi == b; out[m_] = Rb[b][pos[i[m_]], pos[j[m_]]]
        return out
    allk, pe = project(R); ii = allk // n; jj = allk % n; res('proj1')
    Lb = [r.copy() for r in R]; del R
    for b in np.unique(bid[ii]):
        m_ = bid[ii] == b; np.subtract.at(Lb[b], (pos[ii[m_]], pos[jj[m_]]), pe[m_])
    Lb = [0.5 * (l + l.conj().T) for l in Lb]
    allk2, pe2 = project(Lb); resid_F = float(np.sqrt(np.sum(np.abs(pe2) ** 2))); res('proj2')
    lm = []; er = []
    for b in range(len(blocks)):
        Cm = Gb[b] + Lb[b]; Cm = 0.5 * (Cm + Cm.conj().T); ev = np.linalg.eigvalsh(Cm)
        lm.append(float(ev[0])); er.append(float(10 * len(Cm) * np.finfo(float).eps * np.abs(ev).max()))
    out = dict(c=c, n=n, tail=tail, th=[float(t) for t in Z['th']], S0=int(Z['S0']), mu_dual=float(-y0), lmin=min(lm), lmin_blocks=lm, eig_err=max(er),
               resid_F=resid_F, g_lower=float(n * (min(lm) - max(er) - resid_F)))
    out['certified'] = bool(out['g_lower'] > 0)
    out['statement'] = f"h(x) <= {c} for all x with link {out['S0']} on the off-diagonal slice (any phase) and the other three links arbitrary in SU(2); static twist {out['th']}; s<=2 float model"
    json.dump(out, open(os.path.join(d, 'verify.json'), 'w'), indent=1); print(json.dumps({k: v for k, v in out.items() if k != 'lmin_blocks'}, indent=1)); res('verify')
