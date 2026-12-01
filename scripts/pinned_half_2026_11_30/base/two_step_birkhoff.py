"""Structure-aware Birkhoff for the 1-dynamic-link pattern P4adj (4 faces pinned, complement two adjacent faces):
dynamic link W, no Gauss law, kinetic k(x y^{-1}) at w, per-step potential D_theta(W) = f(W) f(b W), b ~ exp(i theta sigma3)
(gauge-class reduction).  Grouping P = ...(K D_u K) D_{u+1} (K D_{u+2} K)... gives tau(P_{2n}) <= sup_theta tau(K D_theta K)^n
for ANY interface trajectory (the D's between blocks are diagonal and do not change cross-ratios).
tau(G) = tanh(Delta(G)/4), Delta = log sup cross-ratio of the kernel G = K D K.  Here: NUMERIC estimate of sup cross-ratio
(sampled points + local refinement); compared with the structure-blind single-step value tau(K) = (R-1)/(R+1), R = 520.54."""
import numpy as np, sys, time, os, resource
sys.path.insert(0, __file__.rsplit('/', 1)[0]); sys.path.insert(0, __file__.rsplit('/', 2)[0])
from dmat import *
from scipy.optimize import minimize

S = 10; idx, _ = basis(S); lam = W779 ** cas(S)
def Dop(theta, T=10):
    b = su2_from(2 * theta, [0, 0, 1])           # exp(-i theta sigma3): class angle theta
    F1 = fmat(S)
    F2 = np.zeros((len(idx), len(idx)), complex)
    for t in range(T + 1):
        Db = Dj(t, b, 'id')
        for a in range(t + 1):
            for c in range(t + 1):
                if abs(Db[a, c]) > 1e-15:
                    F2 += fcoef(t) * Db[a, c] * Ymat(S, t, c, a).toarray()   # chi_t(bW) = sum D_ac(b) D_ca(W)
    return F1 @ F2       # commuting multiplication operators (compressions: product of compressions ~ compression, tail tiny)
def kernel_matrix(theta, pts):
    A = (lam[:, None] * Dop(theta)) * lam[None, :]
    Phi = np.array([phi(S, U) for U in pts])
    return np.real(Phi @ A @ Phi.conj().T)
def logcr_max(L):
    # max over i,i',j,j' of L_ij + L_i'j' - L_ij' - L_i'j
    best = -1; arg = None
    for i in range(L.shape[0]):
        d = L[i][None, :] - L          # d[i', j] = L_ij - L_i'j
        v = d.max(1) + (-d).max(1)
        k = np.argmax(v)
        if v[k] > best: best = v[k]; arg = (i, k)
    return best, arg
if __name__ == "__main__":
    rng = np.random.default_rng(11)
    pts = rand_su2(rng, 300) + [np.eye(2, dtype=complex), -np.eye(2, dtype=complex)]
    print('structure-blind single step: tau(K) = 0.996165 (rate 0.00384)')
    f2 = sum((s + 1) ** 2 * W779 ** (2 * s * (s + 2)) for s in range(40)); f2p = sum((-1) ** s * (s + 1) ** 2 * W779 ** (2 * s * (s + 2)) for s in range(40))
    R2 = f2 / f2p; print(f'K^2 alone (D = 1): R = {R2:.4f}, tau = {(R2-1)/(R2+1):.5f}')
    out = []
    for theta in np.linspace(0, np.pi, 7):
        t0 = time.time()
        G = kernel_matrix(theta, pts)
        assert G.min() > 0, G.min()
        L = np.log(G); Dl, arg = logcr_max(L)
        tau = np.tanh(Dl / 4)
        print(f'theta={theta:.3f}: sampled Delta = {Dl:.4f}, tau(KDK) >= {tau:.5f} -> per-step rate <= {-0.5*np.log(tau):.4f} '
              f'(G min {G.min():.3e} max {G.max():.3e}; {time.time()-t0:.0f}s)', flush=True)
        out.append((theta, Dl))
    print('cpu', time.process_time(), 'rss MiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024,
          'MemAvailable GiB', int([l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]) / 2**20)
