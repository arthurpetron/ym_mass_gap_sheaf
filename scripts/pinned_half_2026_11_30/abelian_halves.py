"""Abelian comparisons for 3+1D pinned halves (exact diagonalisation, electric/charge basis).
(1) U(1) half-cube, Sigma plaquette angle theta (matched q = w^3): charge basis n_e in [-N,N] on the 4 gauge-fixed links.
(2) Z2 pinned halves (n,L,L) of general size, Sigma pinned to a flux pattern; states = electric configurations e_l in {0,1}
    on dynamic links with Gauss law at interior vertices only (Sigma vertices unconstrained = boundary charges).
    T = M^{1/2} K M^{1/2}, K = prod q_k^{e_l}, M = prod_p (1 + q_p zeta_p F_p) (F_p flips the dynamic links of p).
    'singlet' = even total Sigma-charge parity (invariant under the residual global Z2 = stabilizer of zeta)."""
import numpy as np, itertools, sys, time
from scipy.sparse.linalg import LinearOperator, eigsh
import scipy.sparse as sp
q = (779 / 1000) ** 3

def u1_half_cube(theta, N=3):
    ns = np.arange(-N, N + 1); d = len(ns)
    g = np.meshgrid(*([ns] * 4), indexing='ij')
    E = sum(x ** 2 for x in g) + sum((g[e] - g[e - 1]) ** 2 for e in range(4))
    Kh = q ** (E / 2.0)
    Fz = q ** ((ns[:, None] - ns[None, :]) ** 2).astype(float)
    ks = np.arange(-2 * N, 2 * N + 1)
    def M(x):
        for e in range(3):
            x = np.moveaxis(np.tensordot(Fz, x, axes=([1], [e])), 0, e)
        # f(theta - phi_3) = sum_k q^{k^2} e^{ik theta} e^{-ik phi_3}: shifts n_3 by -k
        y = np.zeros(x.shape, complex)
        for k in ks:
            y += q ** (k * k) * np.exp(1j * k * theta) * np.roll(x, -k, axis=3) * _mask(d, -k, 3, 4)
        x = y; y = np.zeros(x.shape, complex)
        for k in ks:   # far face f(phi0+phi1+phi2+phi3): shift all n_e by +k
            z = x
            for e in range(4):
                z = np.roll(z, k, axis=e) * _mask(d, k, e, 4)
            y += q ** (k * k) * z
        return y
    n = d ** 4
    op = LinearOperator((n, n), matvec=lambda v: (Kh * M(Kh * v.reshape((d,) * 4))).ravel(), dtype=complex)
    ev = np.sort(eigsh(op, k=4, which='LA', tol=1e-12)[0])[::-1]
    return -np.log(ev[1] / ev[0])

def _mask(d, k, axis, nd):
    """zero the entries that wrapped around in np.roll by k along axis."""
    m = np.ones(d)
    if k > 0: m[:k] = 0
    elif k < 0: m[k:] = 0
    sh = [1] * nd; sh[axis] = d
    return m.reshape(sh)

# ---------------- Z2 pinned halves ----------------
def z2_half(dims, sigma_flux=None, qk=q, qp=q, glue_axis=0, k=6):
    """half = box dims (a,b,c), Sigma = face x_glue = dims[glue] (its in-plane links pinned).
    sigma_flux: dict plaquette-index-in-Sigma -> -1 (default all +1); realised by zeta = -1 on suitable Sigma links."""
    d = len(dims)
    sites = list(itertools.product(*[range(n + 1) for n in dims]))
    sid = {s: i for i, s in enumerate(sites)}
    links = []
    for s in sites:
        for mu in range(d):
            if s[mu] < dims[mu]:
                t = list(s); t[mu] += 1; links.append((s, tuple(t), mu))
    lid = {(l[0], l[2]): i for i, l in enumerate(links)}
    onS = lambda s: s[glue_axis] == dims[glue_axis]
    sig = [i for i, l in enumerate(links) if onS(l[0]) and onS(l[1])]
    dyn = [i for i in range(len(links)) if i not in sig]
    plaqs = []
    for s in sites:
        for mu in range(d):
            for nu in range(mu + 1, d):
                if s[mu] < dims[mu] and s[nu] < dims[nu]:
                    sm = list(s); sm[mu] += 1; sn = list(s); sn[nu] += 1
                    plaqs.append([lid[(s, mu)], lid[(tuple(sm), nu)], lid[(tuple(sn), mu)], lid[(s, nu)]])
    # zeta on Sigma links: choose zeta = -1 on a set of Sigma links realising the requested fluxes (simple: flip one link
    # per requested plaquette; fluxes multiply if they share links - caller passes link set directly instead)
    zeta = {l: 1 for l in sig}
    if sigma_flux:
        for l in sigma_flux: zeta[sig[l]] = -1
    interior = [s for s in sites if not onS(s)]
    Sv = [s for s in sites if onS(s)]
    dpos = {l: i for i, l in enumerate(dyn)}; nd = len(dyn)
    # enumerate electric configs satisfying Gauss law at interior vertices: linear algebra over GF(2)
    inc = np.zeros((len(interior), nd), dtype=np.uint8)
    for r, s in enumerate(interior):
        for l in dyn:
            if links[l][0] == s or links[l][1] == s: inc[r, dpos[l]] = 1
    # kernel basis of inc over GF(2)
    A = inc.copy(); piv = []; row = 0
    for col in range(nd):
        p = [r for r in range(row, A.shape[0]) if A[r, col]]
        if not p: continue
        A[[row, p[0]]] = A[[p[0], row]]
        for r in range(A.shape[0]):
            if r != row and A[r, col]: A[r] ^= A[row]
        piv.append(col); row += 1
        if row == A.shape[0]: break
    free = [c for c in range(nd) if c not in piv]
    basisv = []
    for f in free:
        v = np.zeros(nd, dtype=np.uint8); v[f] = 1
        for r, pc in enumerate(piv):
            if A[r, f]: v[pc] = 1
        basisv.append(v)
    B = np.array(basisv)
    nb = len(B); N = 2 ** nb
    codes = np.arange(N)
    bits = ((codes[:, None] >> np.arange(nb)[None, :]) & 1).astype(np.uint8)
    confs = (bits @ B) % 2                       # N x nd
    key = {c.tobytes(): i for i, c in enumerate(confs)}
    kin = qk ** confs.sum(1).astype(float)
    # Sigma charges parity: at Sigma vertex, parity of incident dynamic e
    Sinc = np.zeros((len(Sv), nd), dtype=np.uint8)
    for r, s in enumerate(Sv):
        for l in dyn:
            if links[l][0] == s or links[l][1] == s: Sinc[r, dpos[l]] = 1
    charges = (confs @ Sinc.T) % 2
    tot_par = charges.sum(1) % 2
    # plaquette operators (only plaquettes with >= 1 dynamic link; pure-Sigma ones are constants)
    Mops = []
    for p in plaqs:
        dl = [dpos[l] for l in p if l in dpos]
        if not dl: continue
        sgn = np.prod([zeta[l] for l in p if l not in dpos])
        flip = np.zeros(nd, dtype=np.uint8); flip[dl] = 1
        tgt = np.array([key[((c ^ flip)).tobytes()] for c in confs])
        Mops.append((sgn, tgt))
    def M(x):
        for sgn, tgt in Mops:
            y = np.empty_like(x); y[tgt] = x
            x = x + qp * sgn * y
        return x
    Kh = np.sqrt(kin)
    op = LinearOperator((N, N), matvec=lambda v: Kh * M(Kh * v), dtype=float)
    kk = min(k, N - 2)
    ev, V = eigsh(op, k=kk, which='LA', tol=1e-12) if N > 64 else np.linalg.eigh(np.array([op.matvec(e) for e in np.eye(N)]))
    if N <= 64: ev, V = ev[::-1][:kk], V[:, ::-1][:, :kk]
    o = np.argsort(-ev); ev = ev[o]; V = V[:, o]
    global _last_lam0; _last_lam0 = ev[0]
    par = np.array([np.sum(V[:, i] ** 2 * tot_par) for i in range(kk)])
    full = -np.log(ev[1] / ev[0])
    si = [i for i in range(1, kk) if par[i] < 0.5]
    sing = -np.log(ev[si[0]] / ev[0]) if si else float('nan')
    return full, sing, N, len(sig)

if __name__ == '__main__':
    print('U(1) half-cube, theta scan (N=3 / N=4):')
    for th in np.linspace(0, np.pi, 5):
        print(f'  theta={th:.4f}: m = {u1_half_cube(th, 3):.5f} / {u1_half_cube(th, 4):.5f}', flush=True)
    cases = (('SU(2)-matched weights q_k = q_p = w^3', q, q),
             ('isotropic beta = 0.35 (confined; q_k = e^-2beta, q_p = tanh beta)', np.exp(-0.7), np.tanh(0.35)),
             ('isotropic beta = 0.60 (deconfined)', np.exp(-1.2), np.tanh(0.6)))
    for (label, qk, qp) in cases:
        print('Z2 pinned halves,', label)
        for dims in ((1, 1, 1), (2, 1, 1), (3, 1, 1), (4, 1, 1), (1, 2, 2)):
            for fl in (None, [0]):
                t = time.time()
                full, sing, N, ns = z2_half(dims, sigma_flux=fl, qk=qk, qp=qp)
                print(f'  half {dims} (glued extent {dims[0]}), Sigma flux {"none" if fl is None else "-1 (one zeta=-1)"}: '
                      f'full gap {full:.5f}, singlet gap {sing:.5f}  (dim {N}, {time.time()-t:.1f}s)', flush=True)
