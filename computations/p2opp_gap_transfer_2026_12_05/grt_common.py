"""Gap-transfer certificate helpers.  Link 0 at q(psi) = (sin psi, 0, cos psi, 0) (reduction lemma, P2OPP-SLICE-AND-TAIL §8.2), links 1..3 free.
C(psi)[F,F'] = sum phi0_i0 A[(i0,F),(j0,F')] conj(phi0_j0), A = (r B^_t - E)/s0, same convention as psi_admm2 (g(x_F) = Phi_F^T C conj Phi_F)."""
import numpy as np, scipy.sparse as sp, sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from tblocks import BL, KEYS, SIZES
ST = '/workspace/backchain_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, ST)
from common import phis_q
n = 2744
OFF = np.load(os.path.join(HERE, 'texb_SP4_off.npy')); TOT = int(OFF[-1]); EB = os.path.join(HERE, 'ebt.bin')
S0 = json.load(open(os.path.join(HERE, 'estore.json')))['s0']
def rd(row, b):
    m = SIZES[b]
    with open(EB, 'rb') as f: f.seek((row * TOT + int(OFF[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m)
FIDX = [(BL.IDX4[1, BL.BLK[k]] * 14 + BL.IDX4[2, BL.BLK[k]]) * 14 + BL.IDX4[3, BL.BLK[k]] for k in KEYS]
def q_of(ps): return np.array([np.sin(ps), 0, np.cos(ps), 0])
def build_pair(pss):
    """returns lists (Bpsi, Epsi) of n x n complex128 for each psi in pss (one pass over the blocks)."""
    ph0 = [phis_q(q_of(p))[0] for p in pss]; Bs = [np.zeros((n, n), complex) for _ in pss]; Es = [np.zeros((n, n), complex) for _ in pss]
    for b, k in enumerate(KEYS):
        I = BL.BLK[k]; i0 = BL.IDX4[0, I]; Fi = FIDX[b]; Bt = rd(0, b); E = rd(1, b)
        for j, p0 in enumerate(ph0):
            P = sp.csr_matrix((p0[i0], (Fi, np.arange(len(I)))), shape=(n, len(I)))
            for A, out in ((Bt, Bs[j]), (E, Es[j])):
                X = P @ A; out += (P.conj() @ X.T).T
    return [0.5 * (B + B.conj().T) / S0 for B in Bs], [0.5 * (E + E.conj().T) / S0 for E in Es]
def evalq(Cm, QF):
    """Phi_F^T C conj Phi_F at free-link points QF (N,3,4)."""
    ph = [phis_q(QF[:, a]) for a in range(3)]; Phi = np.einsum('ni,nj,nk->nijk', *ph).reshape(len(QF), -1)
    return np.real(np.einsum('ni,ni->n', Phi @ Cm, Phi.conj()))
