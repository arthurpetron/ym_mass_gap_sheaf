import numpy as np, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famsdp import *
th = (np.pi/2, np.pi/2); K = Kern([th]*7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut+1e-8)*K.NORM2
for cT in (0.69, 0.9178):
    GN, GD = family_G(W, sig, tail, {2: slice_q(0.0), 3: slice_q(0.7)}, [1], [0]); n = GN.shape[0]
    F = Fam(['free', 'circ']); Gc = cT*GD - GN
    A = sp.vstack([sp.csr_matrix((F.trace/n)[None,:]), F.Apsd]).tocsc(); bb = np.zeros(A.shape[0]); bb[0] = 1
    sol = scs.SCS(dict(A=A, b=bb, c=F.lin(Gc)), dict(z=1, s=F.cones), eps_abs=1e-9, eps_rel=1e-9, verbose=False, max_iters=100000).solve()
    v = verify(F, Gc, sol, n); v.pop('lmin_blocks'); print(cT, sol['info']['status'], sol['info']['pobj'], v)
    # brute check of min g over family
    rng = np.random.default_rng(0); Q = rng.normal(size=(20000, 4)); P0 = phis_q(Q); ph = rng.uniform(0, 2*np.pi, 20000)
    psi = np.exp(1j*np.outer(ph, np.arange(-2, 3))); Phi = np.einsum('ni,nj->nij', P0, psi).reshape(20000, -1)
    g = np.real(np.einsum('ni,ij,nj->n', Phi.conj(), Gc, Phi)); print('sampled min g', g.min(), 'vs n*lmin', v['g_lower'])
