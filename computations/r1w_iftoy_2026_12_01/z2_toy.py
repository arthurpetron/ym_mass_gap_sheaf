# IF transfer toy (NUMERIC): 2+1D Z2 lattice gauge theory, isotropic Wilson coupling beta, spatial LxL torus,
# temporal gauge, gauge-invariant (zero-charge) sector in the plaquette/winding basis.
# T = M^{1/2} K M^{1/2}, K = prod_links (e^b + e^-b X_link), M = prod_spatial plaquettes e^{b p}.
# Blocking b=2: coarse plaquette = product of the 4 fine plaquettes of a 2x2 block (block Wilson loop).
# Outputs per beta: fine gap; gap seen by local fine observables; gap seen by single-time coarse observables;
# static fibre gaps (T compressed to a fixed coarse-plaquette configuration); Migdal-Kadanoff coarse gap.
import numpy as np, time
from scipy.sparse.linalg import LinearOperator, eigsh
t0 = time.process_time()

def build(L):
    NP = L*L; NB = NP + 2; dim = 1 << NB
    P = lambda i, j: (i % L) + L*(j % L)
    masks = []
    for i in range(L):
        for j in range(L):
            m = (1 << P(i, j)) ^ (1 << P(i, j-1))          # x-link (i,j): bottom of (i,j), top of (i,j-1)
            if j == 0: m ^= 1 << NP                        # W_x along row j=0
            masks.append(m)
            m = (1 << P(i, j)) ^ (1 << P(i-1, j))          # y-link (i,j): left of (i,j), right of (i-1,j)
            if i == 0: m ^= 1 << (NP+1)                    # W_y along column i=0
            masks.append(m)
    idx = np.arange(dim, dtype=np.int64)
    pop = np.zeros(dim, dtype=np.int64)
    for b in range(NP): pop += (idx >> b) & 1
    even = (pop % 2 == 0)
    return dict(L=L, NP=NP, dim=dim, masks=masks, idx=idx, pop=pop, even=even, P=P)

def make_T(S, beta, restrict=None):
    c1 = np.exp(-2*beta)
    sqM = np.exp(0.5*beta*(S['NP'] - 2*S['pop']).astype(float))
    sqM = sqM/sqM.max()
    keep = S['even'] if restrict is None else (S['even'] & restrict)
    keepf = keep.astype(float); idx = S['idx']
    def mv(v):
        v = np.asarray(v).ravel()*sqM*keepf
        for m in S['masks']:
            v = v + c1*v[idx ^ m]
        return v*sqM*keepf
    return LinearOperator((S['dim'], S['dim']), matvec=mv, dtype=float), keep

def top(S, beta, k, restrict=None):
    A, keep = make_T(S, beta, restrict)
    v0 = keep.astype(float)*(1 + 0.01*np.random.default_rng(0).random(S['dim']))
    vals, vecs = eigsh(A, k=k, which='LA', v0=v0, tol=1e-10, maxiter=20000)
    o = np.argsort(-vals); return vals[o], vecs[:, o]

def coarse_label(S):
    L, idx, P = S['L'], S['idx'], S['P']; lab = np.zeros(S['dim'], dtype=np.int64); nb = 0
    for I in range(0, L, 2):
        for J in range(0, L, 2):
            par = np.zeros(S['dim'], dtype=np.int64)
            for (a, c) in [(0, 0), (1, 0), (0, 1), (1, 1)]:
                par ^= (idx >> P(I+a, J+c)) & 1
            lab |= par << nb; nb += 1
    return lab, nb

def visible(vecs, omega, labels, nlab):
    # weight of eigvec k on functions of `labels`: || sum_{x in fibre y} psi_k(x) omega(x) ||_2 over y
    return np.array([np.linalg.norm(np.bincount(labels, weights=vecs[:, k]*omega, minlength=nlab))
                     for k in range(vecs.shape[1])])

L = 4; S = build(L); S2 = build(2)
lab_c, nbc = coarse_label(S)
lab_f = S['idx'] & ((1 << S['NP']) - 1)        # all fine plaquette values (local fine observables), W summed out
print(f"L={L} torus, dim(all bits)={S['dim']}, physical dim={S['even'].sum()}, coarse blocks={nbc}", flush=True)
K = 30; tol = 1e-6
for beta in [0.3, 0.5, 0.7, 0.7613, 0.9, 1.2]:
    vals, vecs = top(S, beta, K)
    om = vecs[:, 0]
    rates = -np.log(vals/vals[0])
    vf = visible(vecs, om, lab_f, 1 << S['NP']); vc = visible(vecs, om, lab_c, 1 << nbc)
    m_all = rates[1]
    m_f = next((rates[k] for k in range(1, K) if vf[k] > tol), np.inf)
    m_c = next((rates[k] for k in range(1, K) if vc[k] > tol), np.inf)
    fib = []; fibW = []
    labW = lab_c | (((S['idx'] >> S['NP']) & 3) << nbc)      # coarse plaquettes + both windings
    for y in range(1 << nbc):
        if bin(y).count('1') % 2: continue
        fv, _ = top(S, beta, 2, restrict=(lab_c == y))
        fib.append(-np.log(fv[1]/fv[0]))
        for wb in range(4):
            fv, _ = top(S, beta, 2, restrict=(labW == (y | (wb << nbc))))
            fibW.append(-np.log(fv[1]/fv[0]))
    bp = np.arctanh(np.tanh(2*beta)**4)        # MK d=3,b=2: move (beta->2beta), decimate: tanh b' = tanh(2b)^4
    A2, keep2 = make_T(S2, bp); D2 = np.column_stack([A2.matvec(e) for e in np.eye(S2['dim'])])
    D2 = D2[np.ix_(keep2, keep2)]; v2, w2s = np.linalg.eigh(D2); o = np.argsort(-v2); v2 = v2[o]; w2s = w2s[:, o]
    w2 = np.zeros((S2['dim'], w2s.shape[1])); w2[keep2] = w2s
    r2 = -np.log(v2/v2[0])
    lab2 = S2['idx'] & ((1 << S2['NP']) - 1)
    vis2 = visible(w2, w2[:, 0], lab2, 1 << S2['NP'])
    m2 = next((r2[k] for k in range(1, len(r2)) if vis2[k] > tol), np.inf)
    print(f"beta={beta:.4f}: fine gap(any)={m_all:.4f} local-fine-visible={m_f:.4f} coarse-visible(single time)={m_c:.4f} "
          f"| static fibre gaps (coarse plaq only) min={min(fib):.4f} max={max(fib):.4f}; (coarse plaq + windings) min={min(fibW):.4f} max={max(fibW):.4f} | MK beta'={bp:.4f} coarse gap/2 (L'=2, local)={m2/2:.4f}"
          f" | -4log tanh(beta)={-4*np.log(np.tanh(beta)):.4f} | CPU {time.process_time()-t0:.0f}s", flush=True)
