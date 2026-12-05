"""Shared reader for texb_SP{SP}.bin (rows 0 = code model T_t, 1 = corrected model T_ex; charge blocks in blocks.py key order)."""
import numpy as np, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
import blocks as BL
KEYS = BL.keys; SIZES = [len(BL.BLK[k]) for k in KEYS]
def load(SP=4):
    off = np.load(os.path.join(HERE, f'texb_SP{SP}_off.npy')); tot = int(off[-1]); fn = os.path.join(HERE, f'texb_SP{SP}.bin')
    def get(row, b):
        n = SIZES[b]
        with open(fn, 'rb') as f:
            f.seek((row * tot + int(off[b])) * 16); return np.frombuffer(f.read(n * n * 16), np.complex128).reshape(n, n).copy()
    return get
def Bhat(T, kh):
    """B^ = K^1/2 T^7 K^1/2 restricted to a block (kh = K^1/2 diagonal on the block); also returns eigvals of T."""
    lam, V = np.linalg.eigh(T); U = kh[:, None] * V; return (U * lam ** 7) @ U.conj().T, lam
def habs(A):
    ev, Q = np.linalg.eigh(0.5 * (A + A.conj().T)); return (Q * np.abs(ev)) @ Q.conj().T
