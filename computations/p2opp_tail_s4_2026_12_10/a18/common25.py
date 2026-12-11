"""A25 shared helpers for the K-real off-centre pipeline (build25.py output in env DATA25; build json build25_<BTAG>.json)."""
import numpy as np, os, json, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common18 import Data, res, n
DATA18 = os.path.join(HERE, 'data18'); DATA25 = os.environ['DATA25']; BTAG = os.environ.get('BTAG', 'kr1')
BINFO = json.load(open(os.path.join(HERE, f'build25_{BTAG}.json'))); npl = int(BINFO['n_plus'])
_Z = np.load(os.path.join(DATA18, 'basis.npz')); Q = np.ascontiguousarray(np.hstack([_Z[f'Q{i}'] for i in range(4)])); Pi1 = _Z['Pi1']; NB = [int(x) for x in _Z['nbs']]; del _Z
class _D(Data):
    def __init__(self): self.Pi1 = Pi1
dd = _D()
def loadC(k): return np.fromfile(os.path.join(DATA25, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
def coefs(p): return [1.0] + [np.cos(m * p) for m in range(1, 5)] + [np.sin(m * p) for m in range(1, 5)]
def Gp(p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * loadC(k)
    return F
def loadL(spec):
    """'c:NAME' -> centre multiplier from data18 (real, Z2xZ2 blocks in Q0..Q3 = K-real block-diagonal); 'k:FILE' -> raw K-real n x n float64."""
    if spec.startswith('c:'):
        w = np.load(os.path.join(DATA18, spec[2:] + '.npz')); assert int(w['D']) == 0; L = np.zeros((n, n)); o = 0
        for b in range(4):
            B = w[f'L0_{b}']; L[o:o + len(B), o:o + len(B)] = B; o += len(B)
        return L
    return np.fromfile(os.path.join(DATA25, spec[2:]), dtype=np.float64).reshape(n, n)
def kreal(Mr, Mi):
    A = Q.T @ (Mr @ Q); B = Q.T @ (Mi @ Q); Gk = np.empty((n, n))
    Gk[:npl, :npl] = A[:npl, :npl]; Gk[npl:, npl:] = A[npl:, npl:]; Gk[:npl, npl:] = -B[:npl, npl:]; Gk[npl:, :npl] = B[npl:, :npl]
    lk = np.sqrt(np.linalg.norm(A[:npl, npl:]) ** 2 + np.linalg.norm(A[npl:, :npl]) ** 2 + np.linalg.norm(B[:npl, :npl]) ** 2 + np.linalg.norm(B[npl:, npl:]) ** 2)
    del A, B; return Gk, float(lk)
def rotor_parts(Lk):
    """U L' U^* = Mr + i Mi with U = Q diag(1_{n+}, i 1_{n-})."""
    Lr = np.zeros((n, n)); Lr[:npl, :npl] = Lk[:npl, :npl]; Lr[npl:, npl:] = Lk[npl:, npl:]; Mr = Q @ Lr @ Q.T; del Lr
    Li = np.zeros((n, n)); Li[:npl, npl:] = -Lk[:npl, npl:]; Li[npl:, :npl] = Lk[npl:, :npl]; Mi = Q @ Li @ Q.T; del Li
    return Mr, Mi
def PV_fro(Lk):
    Mr, Mi = rotor_parts(Lk); a = float(np.linalg.norm(dd.PVfull(Mr))); del Mr; b = float(np.linalg.norm(dd.PVfull(Mi))); del Mi
    return float(np.hypot(a, b))
