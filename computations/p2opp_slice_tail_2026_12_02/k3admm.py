"""Custom blockwise ADMM for the k=3 family certificate (SCS cannot fit in 1 GiB: its m-dependent work ~730 MiB at m=2.44e6).
Works in complex Hermitian block form (sum nb^2 = 1.22e6 complex entries, ~20 MB per block-diagonal matrix).
Moment problem:  min <G_c, X>  s.t.  X in V_F (real span of moment columns),  tr X = n,  X >= 0 (blockwise).
ADMM:  X = Pi_A(Y - U - C/rho);  Y = Pi_K(X + U);  U += X - Y.   S := -rho U is PSD by construction (negative part),
and at convergence G_c - S in V_F^perp + R*I  ->  L := P_perp(S - G_c) gives G_c + L = S - P_V(S - G_c) + ... ; verify checks
lambda_min(G_c + L) rigorously* (Weyl allowance for eigensolver error and for the residual of L in V_F).
Subcommands:  vbuild tag  |  admm tag cpu_secs  |  verify tag
NUMERIC solve; verify is the rigorous* step (s<=2 float model)."""
import numpy as np, scipy.sparse as sp, sys, os, time, json, resource
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
sys.argv = [sys.argv[0], 'noop'] + sys.argv[1:]
import k3                                                     # reuse structure(), columns(), res()  (cmd 'noop' does nothing)
sys.argv = [sys.argv[0]] + sys.argv[2:]
from k3 import structure, columns, res, D
cmd = sys.argv[1]; tag = sys.argv[2]; d = D(tag)
def layout(st):
    nbs = st['nbs']; boff = np.concatenate([[0], np.cumsum(nbs ** 2)]); return boff
def key(st, boff, i, j):
    b = st['bid'][i]; return boff[b] + st['pos'][i] * st['nbs'][b] + st['pos'][j]
def blocks_of(vec, st, boff):
    return [vec[boff[b]:boff[b + 1]].reshape(nb, nb) for b, nb in enumerate(st['nbs'])]
def gc_blocks(st):
    Z = np.load(os.path.join(d, 'X.npz')); X = Z['X']; sig = Z['sig']; tail = float(Z['tail'])
    Ln = np.load(os.path.join(d, 'lin.npz')); c = float(Ln['c']); n = st['n']; sigc = np.where(sig > 0, c, sig)
    G = [np.einsum('ik,k,jk->ij', X[I], sigc, X[I].conj()) - tail / n * np.eye(len(I)) for I in st['blocks']]
    return [0.5 * (g + g.conj().T) for g in G], c, tail, Z
def flat(Bl): return np.concatenate([b.ravel() for b in Bl])
if cmd == 'vbuild':
    st = structure(); boff = layout(st); R, Cc, V = [], [], []; ci = 0; t = time.time()
    for i, j, z in columns(st):
        R.append(key(st, boff, i, j)); Cc.append(np.full(len(i), ci, np.int32)); V.append(z); ci += 1
    Vm = sp.csc_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(Cc))), shape=(int(boff[-1]), ci)); del R, Cc, V
    Vm.sum_duplicates(); Gm = (Vm.conj().T @ Vm).real.tocsc(); Gm.eliminate_zeros()
    sp.save_npz(os.path.join(d, 'Vm.npz'), Vm, compressed=False); sp.save_npz(os.path.join(d, 'Gm.npz'), Gm, compressed=False)
    dg = Gm.diagonal(); off = Gm - sp.diags(dg)
    print('Vm', Vm.shape, 'nnz', Vm.nnz, 'Gm nnz', Gm.nnz, 'diag range', dg.min(), dg.max(), 'max |offdiag|/diag', abs(off).max() / dg.min(), 'secs', time.time() - t); res('vbuild')
def load_V():
    Vm = sp.load_npz(os.path.join(d, 'Vm.npz')).tocsc(); dg = np.asarray(sp.load_npz(os.path.join(d, 'Gm.npz')).diagonal()); return Vm, dg
def coef(Vm, dg, Z): return np.real(Vm.T @ np.conj(Z)) / dg          # P_V(Z) = Vm @ coef  (columns are orthogonal: Gm diagonal)
def psd_split(Wv, st, boff, want_eval=False):
    """Y = Pi_K(W) blockwise; returns Y (flat) and min eigenvalue of W."""
    Y = np.empty_like(Wv); lmin = np.inf
    for b, nb in enumerate(st['nbs']):
        Wb = Wv[boff[b]:boff[b + 1]].reshape(nb, nb); Wb = 0.5 * (Wb + Wb.conj().T); ev, Q = np.linalg.eigh(Wb); lmin = min(lmin, ev[0])
        evp = np.maximum(ev, 0); Y[boff[b]:boff[b + 1]] = ((Q * evp) @ Q.conj().T).ravel()
    return Y, lmin
def lmin_blocks(Fv, st, boff):
    out = []
    for b, nb in enumerate(st['nbs']):
        Fb = Fv[boff[b]:boff[b + 1]].reshape(nb, nb); Fb = 0.5 * (Fb + Fb.conj().T); ev = np.linalg.eigvalsh(Fb)
        out.append((float(ev[0]), float(10 * nb * np.finfo(float).eps * np.abs(ev).max())))
    return out
if cmd == 'admm':
    budget = float(sys.argv[3]); st = structure(); boff = layout(st); n = st['n']
    Gb, c, tail, _ = gc_blocks(st); C = flat(Gb); del Gb; Vm, dg = load_V(); res('load')
    Iv = flat([np.eye(nb, dtype=complex) for nb in st['nbs']]); eI = coef(Vm, dg, Iv)
    print('P_V(I)=I check', np.linalg.norm(Vm @ eI - Iv), flush=True); ee = float(np.sum(dg * eI * eI))
    def proj_A(Z):
        a = coef(Vm, dg, Z); tau = (n - float(np.sum(dg * eI * a))) / ee; return Vm @ (a + tau * eI)
    ck = os.path.join(d, 'admm_ckpt.npz')
    if os.path.exists(ck): w = np.load(ck); Y, U, rho, it0 = w['Y'], w['U'], float(w['rho']), int(w['it'])
    else: Y = Iv.copy(); U = np.zeros_like(C); rho = float(np.linalg.norm(C) / np.sqrt(n)); it0 = 0
    def save(it, extra):
        np.savez(ck + '.tmp.npz', Y=Y, U=U, rho=rho, it=it); os.replace(ck + '.tmp.npz', ck)
        open(os.path.join(d, 'admm_log.jsonl'), 'a').write(json.dumps(dict(time=time.strftime('%F %T'), it=it, rho=rho, **extra)) + '\n')
    ALPHA = float(os.environ.get('ALPHA', '1.6')); nC = float(np.linalg.norm(C))
    t0 = time.process_time(); it = it0; last = time.process_time()
    while True:
        X = proj_A(Y - U - C / rho); Yp = Y; Xh = ALPHA * X + (1 - ALPHA) * Y; W = Xh + U; Y, _ = psd_split(W, st, boff); U = W - Y; it += 1
        if it % 10 == 0:
            rp = float(np.linalg.norm(X - Y)); rd = float(rho * np.linalg.norm(Y - Yp)); obj = float(np.real(np.vdot(C, X)))
            S = -rho * U; a = coef(Vm, dg, C - S); Fv = S + Vm @ a          # = G_c + P_perp(S - G_c)
            info = dict(rp=rp, rd=rd, obj=obj, mu_obj=obj / n, cpu=time.process_time() - t0)
            if it % 50 == 0 or time.process_time() - t0 > budget:
                lb = lmin_blocks(Fv, st, boff); info['lmin_cert_float'] = min(x[0] for x in lb)
            print(it, json.dumps(info), flush=True)
            rpr = rp / max(np.linalg.norm(X), np.linalg.norm(Y)); rdr = rd / nC; info.update(rpr=rpr, rdr=rdr)
            if rpr > 5 * rdr and it % 50 == 0: rho *= 2; U /= 2          # relative residual balancing (scaled form: U = dual/rho)
            elif rdr > 5 * rpr and it % 50 == 0: rho /= 2; U *= 2
            if it % 50 == 0 or time.process_time() - t0 > budget: save(it, info)
            if time.process_time() - t0 > budget: break
    res('admm')
if cmd == 'verify':
    st = structure(); boff = layout(st); n = st['n']; Gb, c, tail, Z = gc_blocks(st); C = flat(Gb); del Gb; Vm, dg = load_V()
    Gm = sp.load_npz(os.path.join(d, 'Gm.npz')).tocsr(); off = abs(Gm - sp.diags(Gm.diagonal())); lamGm = float(np.min(dg - np.asarray(off.sum(1)).ravel()))
    w = np.load(os.path.join(d, 'admm_ckpt.npz')); S = -float(w['rho']) * w['U']
    Sb = [0.5 * (b + b.conj().T) for b in blocks_of(S, st, boff)]; S = flat(Sb); del Sb
    R = S - C; L = R - Vm @ coef(Vm, dg, R); del R, S
    L = flat([0.5 * (b + b.conj().T) for b in blocks_of(L, st, boff)])
    wv = np.real(Vm.T @ np.conj(L)); resid_F = float(np.linalg.norm(wv) / np.sqrt(lamGm))     # ||P_V L||_F <= ||V^* L|| / sqrt(lambda_min(Gm)), Gershgorin
    lb = lmin_blocks(C + L, st, boff); lm = [x[0] for x in lb]; er = [x[1] for x in lb]; res('verify')
    out = dict(method='ADMM dual (S=-rho U), L = P_perp(S - G_c), Weyl: lambda_min(G_c+L-P_V L) >= lambda_min(G_c+L) - eig_err - ||P_V L||_F',
               c=c, n=n, tail=tail, th=[float(t) for t in Z['th']], S0=int(Z['S0']), it=int(w['it']), lamGm_lower=lamGm, lmin=min(lm), lmin_blocks=lm,
               eig_err=max(er), resid_F=resid_F, g_lower=float(n * (min(lm) - max(er) - resid_F)))
    out['certified'] = bool(out['g_lower'] > 0)
    out['statement'] = f"h(x) <= {c} for all x with link {out['S0']} on the off-diagonal slice (any phase, gauge lemma) and the other three links arbitrary in SU(2); static twist {out['th']}; s<=2 float model"
    json.dump(out, open(os.path.join(d, 'verify_admm.json'), 'w'), indent=1); print(json.dumps({k: v for k, v in out.items() if k != 'lmin_blocks'}, indent=1))
