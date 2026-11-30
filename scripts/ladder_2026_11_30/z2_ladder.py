"""Exact transfer-matrix gaps for Z2 lattice gauge theory on free-boundary boxes
(repo geometry: sites [0,a]x[0,b](x[0,c]), internal links only; fringe links are
dangling and gauge-trivial). Isotropic Wilson action beta*sum sigma_p.
Gauge-invariant space = functions of cotree links (maximal-tree gauge).
T = D^{1/2} K D^{1/2},  K = prod_l (1 + e^{-2beta} X_l)  (X_l = flip of the link's
fundamental cut in cotree coordinates),  D = exp(beta*sum_p flux_p).
Output: lambda1/lambda0, m = -log ratio, two-step factor ratio^4.
Group-blind toy (abelian): evidence on width monotonicity / doubling losses only."""
import sys, itertools, math, time, resource
import numpy as np
from scipy.sparse.linalg import eigsh, LinearOperator

def box(dims):
    d = len(dims)
    sites = list(itertools.product(*[range(n+1) for n in dims]))
    sid = {s:i for i,s in enumerate(sites)}
    links = []
    for s in sites:
        for mu in range(d):
            if s[mu] < dims[mu]:
                t = list(s); t[mu] += 1
                links.append((sid[s], sid[tuple(t)], s, mu))
    lid = {(l[2], l[3]): i for i,l in enumerate(links)}
    plaqs = []
    for s in sites:
        for mu in range(d):
            for nu in range(mu+1, d):
                if s[mu] < dims[mu] and s[nu] < dims[nu]:
                    sm = list(s); sm[mu] += 1
                    sn = list(s); sn[nu] += 1
                    plaqs.append([lid[(s,mu)], lid[(tuple(sm),nu)], lid[(tuple(sn),mu)], lid[(s,nu)]])
    return sites, links, plaqs

def setup(dims):
    sites, links, plaqs = box(dims)
    N = len(sites)
    # BFS tree
    adj = [[] for _ in range(N)]
    for i,(u,v,_,_) in enumerate(links):
        adj[u].append((v,i)); adj[v].append((u,i))
    parent = [-1]*N; plink = [-1]*N; seen=[False]*N; seen[0]=True; order=[0]
    for u in order:
        for v,i in adj[u]:
            if not seen[v]:
                seen[v]=True; parent[v]=u; plink[v]=i; order.append(v)
    tree = set(plink[1:])
    cot = [i for i in range(len(links)) if i not in tree]
    cidx = {l:k for k,l in enumerate(cot)}
    n = len(cot)
    # subtree membership for tree links: child side
    children = [[] for _ in range(N)]
    for v in range(1,N): children[parent[v]].append(v)
    def subtree(v):
        out=set(); st=[v]
        while st:
            x=st.pop(); out.add(x); st.extend(children[x])
        return out
    flip = []
    for i,(u,v,_,_) in enumerate(links):
        if i in cidx:
            flip.append(1 << cidx[i])
        else:
            child = v if parent[v]==u else u
            S = subtree(child); m = 0
            for j in cot:
                a,b,_,_ = links[j]
                if (a in S) != (b in S): m |= 1 << cidx[j]
            flip.append(m)
    pmask = []
    for p in plaqs:
        m = 0
        for l in p:
            if l in cidx: m |= 1 << cidx[l]
        pmask.append(m)
    return n, flip, pmask, len(plaqs)

def popparity(x):
    x = x.copy(); p = np.zeros_like(x)
    while True:
        nz = x != 0
        if not nz.any(): break
        p[nz] ^= 1; x[nz] &= x[nz]-1
    return p

def gaps(dims, beta, k=3):
    n, flip, pmask, npl = setup(dims)
    dim = 1 << n
    idx = np.arange(dim, dtype=np.int64)
    E = np.zeros(dim)
    for m in pmask:
        E += 1.0 - 2.0*popparity(idx & m)
    Dh = np.exp(0.5*beta*(E - npl))
    t = math.exp(-2*beta)
    flips = sorted(set(flip)); mult = {}
    for f in flip: mult[f] = mult.get(f,0)+1
    def mv(v):
        v = Dh*np.asarray(v).ravel()
        for f in flip:
            v = v + t*v[idx ^ f]
        return Dh*v
    if dim <= 4:
        M = np.array([mv(e) for e in np.eye(dim)])
        ev = np.sort(np.linalg.eigvalsh(M))[::-1]
    else:
        op = LinearOperator((dim,dim), matvec=mv, dtype=float)
        ev = np.sort(eigsh(op, k=min(k,dim-1), which='LA', tol=1e-12)[0])[::-1]
    r = ev[1]/ev[0] if dim > 1 else 0.0
    return n, r

if __name__ == '__main__':
    d = int(sys.argv[1]); betas = [float(b) for b in sys.argv[2].split(',')]
    shapes = [tuple(int(c) for c in s.split('x')) for s in sys.argv[3].split(',')]
    for sh in shapes:
        for b in betas:
            t0=time.process_time()
            n, r = gaps(sh, b)
            m = -math.log(r) if r>0 else float('inf')
            print(f"d={d} box={'x'.join(map(str,sh))} beta={b:.4f} ncot={n} lam1/lam0={r:.8f} m={m:.6f} twostep={r**4:.6e} cpu={time.process_time()-t0:.1f}s rss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024}MiB", flush=True)
