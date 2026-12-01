"""Vectorised Peter-Weyl evaluation phi_{s,a,b}(U) = sqrt(s+1) D^{s/2}_{ab}(U), s<=2, matching dmat.phi (checked)."""
import numpy as np, sys
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H]
import kstep_birkhoff as KB
ISO = np.zeros((4, 3)); ISO[0, 0] = 1; ISO[1, 1] = ISO[2, 1] = 2 ** -.5; ISO[3, 2] = 1
def D_half(q):   # q (N,4) unit quaternions -> D^{1/2} (N,2,2) in basis m=-1/2,+1/2 ; convention fixed by calibration
    U = np.stack([np.stack([q[:, 0] + 1j * q[:, 1], -q[:, 2] + 1j * q[:, 3]], -1),
                  np.stack([q[:, 2] + 1j * q[:, 3], q[:, 0] - 1j * q[:, 1]], -1)], -2)
    return CAL(U)
CAL = None
def phis(q):
    D1 = D_half(q); N = len(q)
    D2 = np.einsum('ia,nab,nij,bj->nij'.replace('nij,', 'n', 0) if False else 'pi,nab,ncd,qj->npq', np.eye(1), D1, D1, np.eye(1)) if False else None
    K = np.einsum('nab,ncd->nacbd', D1, D1).reshape(N, 4, 4)
    D2 = np.einsum('ip,nij,jq->npq', ISO, K, ISO)
    out = np.concatenate([np.ones((N, 1)), np.sqrt(2) * D1.reshape(N, 4), np.sqrt(3) * D2.reshape(N, 9)], 1)
    return out
def calibrate():
    global CAL
    rng = np.random.default_rng(0); q = rng.normal(size=(5, 4)); q /= np.linalg.norm(q, axis=1)[:, None]
    ref = np.array([KB.phi(2, KB.q2m(x)) for x in q])
    for nm, f in [('id', lambda U: U), ('T', lambda U: np.swapaxes(U, 1, 2)), ('C', np.conj), ('CT', lambda U: np.conj(np.swapaxes(U, 1, 2))),
                  ('P', lambda U: U[:, ::-1, ::-1]), ('PT', lambda U: np.swapaxes(U, 1, 2)[:, ::-1, ::-1]), ('PC', lambda U: np.conj(U[:, ::-1, ::-1])),
                  ('PCT', lambda U: np.conj(np.swapaxes(U, 1, 2))[:, ::-1, ::-1])]:
        CAL = f
        if np.abs(phis(q) - ref).max() < 1e-12: return nm, float(np.abs(phis(q) - ref).max())
    CAL = None; raise RuntimeError('no calibration matched')
print('fastphi calibration:', calibrate())
def vals(Wt, q):
    """Wt (14,14,14,14,m); q (N,4,4) -> v (N,m) = sum Wt[abcd k] phi(q1)_a ... phi(q4)_d"""
    q = q / np.linalg.norm(q, axis=2)[:, :, None]; N = len(q)
    p = [phis(q[:, i]) for i in range(4)]
    x = np.einsum('abcdk,na->nbcdk', Wt, p[0], optimize=True)
    x = np.einsum('nbcdk,nb->ncdk', x, p[1]); x = np.einsum('ncdk,nc->ndk', x, p[2]); return np.einsum('ndk,nd->nk', x, p[3])
