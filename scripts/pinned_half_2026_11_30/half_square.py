"""2+1D pinned half, glued extent n=1, transverse L=1 (half-square: one pinned Sigma link).
Gauge-fixed coordinate: W = U_xv V U_wy^{-1}; Sigma tree => static zeta gauge-equivalent to 1 (Lemma P2).
T_pin = M^{1/2} K M^{1/2}, K = w^{3 cas} (far link + two Sigma-vertex rotations), M = f(W).
Compared with: unpinned 1x1 box (gauge-invariant = class functions, K = w^{4 cas}), and U(1)/Z2 analogues.
Sector label: J of the residual diagonal SU(2) (conjugation); J=0 = the sector seen by gauge-invariant
observables under static pinning."""
import numpy as np, sys, time, resource
sys.path.insert(0, __file__.rsplit("/", 1)[0]); from rotor import *
from scipy.linalg import eigh, eig, expm

def su2_half(S, kin=3, w=W779, shift=None):
    idx, pos = basis(S)
    F = fmat(S, w, shift=shift); c = cas(S)
    K12 = w ** (kin * c / 2)
    Sop = K12[:, None] * F * K12[None, :]
    Gr, Gc = gens(S); Cj = casimir_of([Gr[a] + Gc[a] for a in range(3)])
    ev, V = eigh(Sop)
    order = np.argsort(-ev); ev = ev[order]; V = V[:, order]
    Jl = np.einsum("ij,ij->j", V, Cj @ V)
    return ev, Jl, Sop, Gr, Gc, F, c

def report(name, ev, Jl, k=8):
    print(name)
    for i in range(k):
        J = (-1 + np.sqrt(1 + 4 * Jl[i])) / 2
        print(f"   {i}: lam/lam0 = {ev[i]/ev[0]:.8f}  m = {-np.log(ev[i]/ev[0]) if i else 0:.5f}  J = {J:.3f}")
    sing = [i for i in range(len(ev)) if Jl[i] < 1e-6]
    i1 = sing[1]
    print(f"   singlet gap m = {-np.log(ev[i1]/ev[0]):.5f};  full gap m = {-np.log(ev[1]/ev[0]):.5f}")
    return -np.log(ev[i1]/ev[0]), -np.log(ev[1]/ev[0])

if __name__ == '__main__':
    t0 = time.time()
    for S in (12, 16, 20):
        ev, Jl, *_ = su2_half(S)
        print('S =', S); report('SU(2) pinned half-square (kin=3)', ev, Jl)
    ev, Jl, *_ = su2_half(20, kin=4)
    report('SU(2) unpinned 1x1 box (kin=4), singlet = gauge invariant', ev, Jl)
    # U(1)
    q = W779 ** 3
    for kin, name in ((3, 'U(1) pinned half-square'), (4, 'U(1) unpinned 1x1 box')):
        ns, K, F = u1_ops(30, q)
        K12 = K ** (kin / 2)
        e = np.sort(np.linalg.eigvalsh(K12[:, None] * F * K12[None, :]))[::-1]
        print(name, 'm =', -np.log(e[1] / e[0]), ' next', -np.log(e[2] / e[0]))
    # Z2 matched: f_Z2(W) = 1 + q W, kinetic per link 1 + q X (q matched)
    for kin, name in ((3, 'Z2 pinned half-square'), (4, 'Z2 unpinned 1x1 box')):
        Fz = np.diag([1 + q, 1 - q]); Kz = np.array([1.0, q ** kin])  # Fourier basis: chars 0,1
        H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
        Fc = H @ Fz @ H
        e = np.sort(np.linalg.eigvalsh(np.sqrt(Kz)[:, None] * Fc * np.sqrt(Kz)[None, :]))[::-1]
        print(name, 'm =', -np.log(e[1] / e[0]))
    print('cpu', time.process_time(), 'maxrss MiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
