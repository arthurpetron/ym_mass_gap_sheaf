"""A95 common: exact L_psi pieces (A71 definition, no K-real rotation): H(psi) = scatter(va Z va^dagger), G = PVfull(H) (complex Hermitian n x n; unitary rotation to K-real basis does not change norms). U(1)-false."""
import sys, os, math, json, time
os.environ.setdefault('DATA25', '/tmp/ym35/a70/k_p11'); os.environ.setdefault('BTAG', 'a70p11')
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl, scipy.sparse as sp
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
import common25 as C25
n = C25.n; dq = 14; C0c = 0.715
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0']); kh = BL.kh
I = BL.BLK[keys[b00]]; A4 = np.array(np.unravel_index(I, (dq,) * 4)); rest = [a for a in range(4) if a != S0]
RO = np.ravel_multi_index(A4[rest], (dq,) * 3); SS = A4[S0]; KH = kh[I]
Rsp = sp.csr_matrix((np.ones(m), (RO, np.arange(m))), shape=(n, m))  # H = R N R^T
Pi1 = C25.Pi1
ev, U = np.linalg.eigh(Pi1); Bc = np.ascontiguousarray(U[:, ev > 0.5])  # 196 x 55 orthonormal range basis of Pi1
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def va_of(psi): ph = phis_q(np.array([np.sin(psi), 0, np.cos(psi), 0]))[0]; return ph[SS] * KH
def Hof(Z, psi):
    """H = R (D Z D^dagger) R^T, D = diag(va(psi)); Z m x m complex (any). returns complex n x n."""
    va = va_of(psi); N = (va[:, None] * Z) * va.conj()[None, :]
    X = Rsp @ N; return (Rsp @ X.T).T  # (R N R^T) = R (R N^T)^T
def PVr(M):
    """PVfull on a REAL n x n matrix (A71 C25.dd.PVfull)."""
    return C25.dd.PVfull(np.ascontiguousarray(M))
def Gof(Z, psi):
    """G = PV(H) complex Hermitian n x n as (Gr, Gi) real parts; Z Hermitian => H Hermitian."""
    H = Hof(Z, psi); Gr = PVr(H.real); Gi = PVr(H.imag); return Gr, Gi
