
"""Sanity check of the vertex-cancellation tail lemma on an exactly computable U(1) toy (lemma is U(1)-true).
Ring of L=2 links, n=6 temporal steps (5 slices), group U(1) discretised by N equispaced points (exact for degree < N).
k(th) = sum_{|q|<=M} w^{q^2} e^{iq th}, k_S = |q|<=S part.  Two plaquettes per slice: k(u0-u1), k(u1-u0+beta).
Checks max_{x,y} |B_S/B - 1| <= E_bound(gamma, gamma2, eps) with gamma, gamma2, eps computed for the same discrete measure."""
import sys; sys.path.insert(0, '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10')
import numpy as np, itertools, json
from comb_bound import E_bound
N = 64; M = 7
th = 2*np.pi*np.arange(N)/N
def kf(x, lo, hi, w):
    q = np.arange(-hi, hi+1); q = q[np.abs(q) >= lo]
    return np.real(np.sum(w**(q**2)[:,None] * np.exp(1j*q[:,None]*x[None,:]), 0))
res = {}
for (w, S) in [(0.6,1),(0.6,2),(0.7,2),(0.75,3),(0.5,1)]:
    d = (th[:,None] - th[None,:]).ravel()
    kk = kf(d,0,M,w).reshape(N,N)/N; ks = kf(d,0,S,w).reshape(N,N)/N      # measure weight 1/N folded in
    beta = N//4
    # slice multiplication: m(u0,u1) = k(u0-u1) k(u1-u0+beta)
    i0, i1 = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    kv = kf(th,0,M,w)
    m = kv[(i0-i1)%N] * kv[(i1-i0+beta)%N]
    mflat = m.ravel()
    def chain(kmat):
        # B = K m K m ... K  (6 K, 5 m) on states (u0,u1); K = kmat (x) kmat
        B = np.kron(kmat, kmat)
        for _ in range(5):
            B = (B * mflat[None,:]) @ np.kron(kmat, kmat)
        return B
    B = chain(kk); BS = chain(ks)
    assert B.min() > 0
    err = np.max(np.abs(BS/B - 1))
    # constants for the same measure (c0 = 0 by translation invariance)
    kg = kf(th, S+1, M, w); k0 = kv
    Kc = np.stack([np.roll(kv, c) for c in range(N)])    # Kc[c,u] = k(u-c)
    num = np.einsum('u,au,bu,cu->abc', kg, Kc, Kc, Kc); den = np.einsum('u,au,bu,cu->abc', k0, Kc, Kc, Kc)
    gam = np.max(np.abs(num/den))
    num2 = np.einsum('u,au,bu,cu->abc', kg, np.stack([np.roll(kg,c) for c in range(N)]), Kc, Kc)
    den2 = np.einsum('u,au,bu,cu->abc', k0, Kc, Kc, Kc)
    gam2 = np.max(np.abs(num2/den2))
    eps = np.max(np.abs(kg/k0))
    E, F, nm = E_bound(gam, gam2, eps, L=2, n=6)
    print(f'w={w} S={S}: max|B_S/B-1| = {err:.4e}   E_bound = {E:.4e}  (gamma={gam:.3e}, gamma2={gam2:.3e}, eps={eps:.3e})  holds={err<=E}', flush=True)
    res[f'w{w}_S{S}'] = dict(err=float(err), E=float(E), gamma=float(gam), gamma2=float(gam2), eps=float(eps), holds=bool(err<=E))
json.dump(res, open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/toy_u1_check.json','w'), indent=1)
