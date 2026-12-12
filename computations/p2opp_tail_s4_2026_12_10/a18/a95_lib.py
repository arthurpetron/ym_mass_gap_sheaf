"""A95 library: assemble full Zhat_k (1468 x 1468) from the stored entry-orbit reps (Sym94, proved); exact L_psi pieces (A71 definition: H(psi) = R (D Z D^dag) R^T, G = PV(H), PV = Pi1 x Pi1 x Pi1 on the 3 link pairs)
in PV-COMPRESSED coordinates (c in R^(55^3), ||G||_F = ||c||); psi-Fourier coefficients (degree <= 4, 9-point sampling); Lanczos op norms. U(1)-false, rigorous* (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_bands import *
import scipy.sparse as sp, scipy.sparse.linalg as spl
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
A95 = '/tmp/ym35/a95'; REPD = A95 + '/reps'; MOD = A95 + '/modef'
dq = 14; n = dq ** 3
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0']); kh = BL.kh
Ib = BL.BLK[keys[b00]]; A4 = np.array(np.unravel_index(Ib, (dq,) * 4)); rest = [a for a in range(4) if a != S0]
RO = np.ravel_multi_index(A4[rest], (dq,) * 3); SS = A4[S0]; KH = kh[Ib]
Rsp = sp.csr_matrix((np.ones(m), (RO, np.arange(m))), shape=(n, m))
Pi1 = np.load(os.path.join(HERE, 'data18', 'basis.npz'))['Pi1']; ev_, U_ = np.linalg.eigh(Pi1); Bc = np.ascontiguousarray(U_[:, ev_ > 0.5]); R1 = Bc.shape[1]; del ev_, U_
BcT = np.ascontiguousarray(Bc.T)
PSI = 2 * np.pi * np.arange(9) / 9
def va_of(psi): ph = phis_q(np.array([np.sin(psi), 0, np.cos(psi), 0]))[0]; return ph[SS] * KH
def Hparts(Z, psi):
    """(Hr, Hi) real n x n parts of H = R (D Z D^dagger) R^T."""
    va = va_of(psi); N_ = (va[:, None] * Z) * va.conj()[None, :]; out = []
    for P_ in (np.ascontiguousarray(N_.real), np.ascontiguousarray(N_.imag)):
        X = Rsp @ P_; Hh = (Rsp @ np.ascontiguousarray(X.T)).T; out.append(np.ascontiguousarray(Hh)); del X
    return out
def compress(M):
    T = M.reshape(dq, dq, dq, dq, dq, dq).transpose(0, 3, 1, 4, 2, 5).reshape(196, 196, 196)
    T = (BcT @ T.reshape(196, -1)).reshape(R1, 196, 196); T = np.matmul(BcT, T); T = T @ Bc; return T  # (R1,R1,R1)
def expand(c):
    T = c @ BcT; T = np.matmul(Bc, T); T = (Bc @ T.reshape(R1, -1)).reshape(196, 196, 196)
    return np.ascontiguousarray(T.reshape(dq, dq, dq, dq, dq, dq).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def cpsi(Z):
    """compressed (re, im) coordinate arrays of G(psi_j), j = 0..8, for Hermitian Z: returns array (9, 2, R1, R1, R1)"""
    out = np.empty((9, 2, R1, R1, R1))
    for j, p in enumerate(PSI):
        Hr, Hi = Hparts(Z, p); out[j, 0] = compress(Hr); del Hr; out[j, 1] = compress(Hi); del Hi
    return out
def fourier(C):
    """C (9,2,..) -> dict: 0: C0, ('c',m): A_m, ('s',m): B_m (m=1..8)"""
    d = {0: C.mean(axis=0)}
    for mm in range(1, 9):
        d[('c', mm)] = (2.0 / 9) * np.tensordot(np.cos(mm * PSI), C, axes=(0, 0)); d[('s', mm)] = (2.0 / 9) * np.tensordot(np.sin(mm * PSI), C, axes=(0, 0))
    return d
# ---- full Zhat_k assembly from stored rep-mode files ----
def pair_list(): return [(A, B) for A in range(nbands) for B in range(A, nbands)]
def build_maps():
    """REPG (m,m) int32 global rep id (-1 in strictly lower band blocks), GG (m,m) int8, SGN (m,m) float32; tot = number of reps"""
    REPG = np.full((m, m), -1, np.int32); GG = np.zeros((m, m), np.int8); SGN = np.zeros((m, m), np.float32); tot = 0; offs = {}
    for (A, B) in pair_list():
        z = np.load(f'{REPD}/pair_{A}_{B}.npz'); ra, rb, idxm, gm = z['ra'], z['rb'], z['idxm'], z['gm']; bA = np.array(bands[A]); bB = np.array(bands[B])
        gr = bA[:, None] + 0 * bB[None, :]; gc = bB[None, :] + 0 * bA[:, None]
        a0 = bA[ra[idxm]]; b0 = bB[rb[idxm]]; sgn = np.empty(idxm.shape, np.float32)
        for g in range(len(GD)):
            msk = gm == g; sgn[msk] = GD[g][2][a0[msk]] * GD[g][2][b0[msk]]
        REPG[np.ix_(bA, bB)] = tot + idxm; GG[np.ix_(bA, bB)] = gm; SGN[np.ix_(bA, bB)] = sgn; offs[(A, B)] = tot; tot += len(ra)
    return REPG, GG, SGN, tot
def mode_vec(mdict, k):
    return np.fromfile(f'{MOD}/m_{mdict[k]}.bin', complex)
def finv(g, k):
    """f_g^{-1} k: apply the D4 element inverse to the integer mode k (f's are signed coordinate permutations)"""
    f = GD[g][0]; 
    for gg in range(len(GD)):
        if f(GD[gg][0](k)) == k and GD[gg][0](f(k)) == k: return GD[gg][0](k)
    raise RuntimeError
def assemble_up(k, mdict, REPG, GG, SGN):
    """upper(+diag) band blocks of Zhat_k (lower blocks 0): Zhat_k[a,b] = SGN * Zhat_{f_g^{-1} k}[a0,b0] with (a,b) = g(a0,b0)"""
    Z = np.zeros((m, m), complex); msk = REPG >= 0
    for g in range(len(GD)):
        v = mode_vec(mdict, finv(g, k)); sel = msk & (GG == g); Z[sel] = SGN[sel] * v[REPG[sel]]
    return Z
def full_zhat(k, mdict, REPG, GG, SGN):
    Zk = assemble_up(k, mdict, REPG, GG, SGN); Zm = assemble_up((-k[0], -k[1]), mdict, REPG, GG, SGN)
    low = (REPG < 0)  # strictly lower blocks: Zhat_k[b,a] = conj(Zhat_{-k}[a,b])  (Hermitian Z(x))
    Zfull = Zk + np.where(low, Zm.conj().T, 0); return Zfull
