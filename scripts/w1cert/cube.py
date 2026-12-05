"""Cube graph (W = 1 internal links), spin networks, explicit evaluation, and the
per-vertex factorised matrix elements <sigma| prod_p chi_{x_p}(U_p) |tau>."""
import itertools, functools, numpy as np
from su2 import *

V = list(itertools.product([0, 1], repeat=3))
vid = {v: i for i, v in enumerate(V)}
E = []  # oriented low -> high
for v in V:
    for d in range(3):
        if v[d] == 0:
            u = list(v); u[d] = 1; E.append((vid[v], vid[tuple(u)]))
F = []  # faces: list of (edge, forward?) in loop order
for (i, j) in [(0, 1), (0, 2), (1, 2)]:
    l = 3 - i - j
    for c in (0, 1):
        b = [0, 0, 0]; b[l] = c
        p0 = tuple(b); p1 = list(b); p1[i] = 1; p1 = tuple(p1)
        p3 = list(b); p3[j] = 1; p3 = tuple(p3); p2 = list(p1); p2[j] = 1; p2 = tuple(p2)
        cyc = [p0, p1, p2, p3]; loop = []
        for a, bb in zip(cyc, cyc[1:] + cyc[:1]):
            ia, ib = vid[a], vid[bb]
            if (ia, ib) in E: loop.append((E.index((ia, ib)), True))
            else: loop.append((E.index((ib, ia)), False))
        F.append(loop)
edge_faces = [[p for p, L in enumerate(F) if any(e == x for x, _ in L)] for e in range(12)]
assert all(len(x) == 2 for x in edge_faces)
fwd = {(p, e): f for p, L in enumerate(F) for e, f in L}
inc = [[e for e in range(12) if v in E[e]] for v in range(8)]  # incident edges (sorted)
# faces at vertex: for each face through v, the two incident edges it uses
faces_at = []
for v in range(8):
    lst = []
    for p, L in enumerate(F):
        es = [e for e, _ in L if v in E[e]]
        if es: lst.append((p, es[0], es[1]))
    faces_at.append(lst)
c4 = lambda S: S * (S + 2)

def ok_vertex(Ss):
    a, b, c = Ss
    return (a + b + c) % 2 == 0 and a <= b + c and b <= a + c and c <= a + b

def networks(C, smax=8):
    out = []; s = [0] * 12
    last = {}
    for v in range(8): last.setdefault(max(inc[v]), []).append(v)
    def rec(i, tot):
        if i == 12: out.append(tuple(s)); return
        for x in range(smax + 1):
            t = tot + c4(x)
            if t > C: break
            s[i] = x
            if all(ok_vertex([s[e] for e in inc[v]]) for v in last.get(i, [])): rec(i + 1, t)
        s[i] = 0
    rec(0, 0); return out

@functools.lru_cache(maxsize=None)
def iota(v, Ss):
    """vertex intertwiner: invariant of (conj D on out-slots) x (D on in-slots), slots = inc[v]."""
    T = threej(*Ss)
    for slot, e in enumerate(inc[v]):
        if E[e][0] == v:  # out-edge -> conj D -> apply eps on that slot
            T = np.moveaxis(np.tensordot(eps(Ss[slot]), T, axes=([1], [slot])), 0, slot)
    return T

def psi(sig, Ds):
    """explicit spin-network function; Ds[e][S] = D^{S/2}(U_e). Normalised: prod sqrt(d)."""
    # contract: for each edge D[m_e(at source), n_e(at target)]
    letters = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    src = {e: letters[e] for e in range(12)}; tgt = {e: letters[12 + e] for e in range(12)}
    ops, subs = [], []
    for e in range(12):
        ops.append(Ds[e][sig[e]]); subs.append(src[e] + tgt[e])
    for v in range(8):
        ops.append(iota(v, tuple(sig[e] for e in inc[v])))
        subs.append(''.join(src[e] if E[e][0] == v else tgt[e] for e in inc[v]))
    val = np.einsum(','.join(subs) + '->', *ops, optimize='greedy')
    return val * np.sqrt(np.prod([s + 1 for s in sig]))

def face_holonomy(p, qs):
    h = np.array([1.0, 0, 0, 0])
    for e, f in F[p]:
        h = qmul(h, qs[e] if f else qinv(qs[e]))
    return h

# ---------- factorised matrix elements ----------
@functools.lru_cache(maxsize=None)
def Lten(A, B, K):
    """edge left factor L[mA,mB,kappa] = (eps_a x 1) CG(a,b->k)."""
    C = cg_tensor(A, B, K)
    return np.tensordot(eps(A), C, axes=([1], [0]))

@functools.lru_cache(maxsize=None)
def Rten(e, Xp, Xq, K):
    """edge right factor R[r,u,kappa] = (eps on backward slots) CG(xp,xq->k)[r,u,-kappa] (-1)^{k-kappa}/sqrt(2k+1).
    slot order: faces edge_faces[e] = (p, q), p<q."""
    p, q = edge_faces[e]
    C = cg_tensor(Xp, Xq, K)[:, :, ::-1].copy()  # index kappa -> -kappa
    ph = np.array([(-1) ** ((K - kap) // 2) for kap in ms(K)]) / np.sqrt(K + 1)
    C = C * ph[None, None, :]
    if not fwd[(p, e)]: C = np.tensordot(eps(Xp), C, axes=([1], [0]))
    if not fwd[(q, e)]: C = np.moveaxis(np.tensordot(eps(Xq), C, axes=([1], [1])), 0, 1)
    return C

@functools.lru_cache(maxsize=None)
def ab_part(v, As, Bs, Ks):
    es = inc[v]
    Ls = [Lten(As[i], Bs[i], Ks[i]) for i in range(3)]
    return np.einsum('abc,def,adx,bey,cfz->xyz', iota(v, As), iota(v, Bs), *Ls, optimize=True)

@functools.lru_cache(maxsize=None)
def x_part(v, Xs6, Ks):
    """Xs6: face spins of all 6 faces (only those at v used). Ks for inc[v]."""
    es = inc[v]
    # index letters for the 3 face indices at v
    fl = {p: 'pqr'[i] for i, (p, e1, e2) in enumerate(faces_at[v])}
    subs, ops = [], []
    for i, e in enumerate(es):
        p, q = edge_faces[e]
        ops.append(Rten(e, Xs6[p], Xs6[q], Ks[i])); subs.append(fl[p] + fl[q] + 'xyz'[i])
    return np.einsum(','.join(subs) + '->xyz', *ops)

@functools.lru_cache(maxsize=None)
def vert(v, As, Bs, Xs, Ks):
    return float(np.sum(ab_part(v, As, Bs, Ks) * x_part(v, Xs, Ks)))

def krange(A, B, Xp, Xq):
    lo = max(abs(A - B), abs(Xp - Xq)); hi = min(A + B, Xp + Xq)
    if (A + B - lo) % 2 or (Xp + Xq - lo) % 2: return []
    return list(range(lo, hi + 1, 2))

_letters = 'abcdefghijkl'
_sub = ','.join(''.join(_letters[e] for e in inc[v]) for v in range(8)) + '->'

def melem(sig, tau, X, absval=False):
    """<sigma| prod_p chi_{X_p/2}(U_p) |tau> (X doubled face spins). absval: same network with |vertex values|."""
    kr = []
    for e in range(12):
        p, q = edge_faces[e]
        r = krange(sig[e], tau[e], X[p], X[q])
        if not r: return 0.0
        kr.append(r)
    ts = []
    for v in range(8):
        es = inc[v]; As = tuple(sig[e] for e in es); Bs = tuple(tau[e] for e in es)
        T = np.zeros(tuple(len(kr[e]) for e in es))
        for idx in itertools.product(*[range(len(kr[e])) for e in es]):
            Ks = tuple(kr[es[i]][idx[i]] for i in range(3))
            val = vert(v, As, Bs, X, Ks)
            T[idx] = abs(val) if absval else val
        ts.append(T)
    val = np.einsum(_sub, *ts, optimize='greedy')
    N = np.sqrt(np.prod([s + 1 for s in sig]) * np.prod([s + 1 for s in tau]))
    return float(val * N)
