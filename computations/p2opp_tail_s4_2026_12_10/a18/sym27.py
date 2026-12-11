"""A27 goal 1: search for the a1 <-> a2 swap operator S12 on (C^14)^{x3} (NUMERIC, float).  Candidates S = perm o (A (x) A (x) A) o [conj]
with A in {I, inv, inv.c_i, inv.c_j, inv.c_k, c_i, c_j, c_k} (inv: f(g) -> f(g^-1); c_x: f(g) -> f(x g x^-1), from phis_q by least squares),
perm in S_3 on the three free links, optional antilinear coefficient conjugation.  Defect for each candidate and psi' in {psi, pi-psi, -psi, pi+psi}:
||S M_od(psi) S^-1 v - M_do(psi') v|| / ||M_do(psi') v|| on random probes v, M = U G' U^* rebuilt from the K-real Fourier data (data26/kod, data26/kdo).
usage: sym27.py psi"""
import numpy as np, sys, os, json, itertools, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data26/kod')); os.environ.setdefault('BTAG', 'kod')
from common25 import Q, npl, n, coefs
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']; from common import phis_q; sys.argv = argv
psi = float(argv[1]); d = 14
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(5); qs = rng.normal(size=(400, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
def fit(q2):
    Rt, res_, *_ = np.linalg.lstsq(Pq, phis_q(q2), rcond=None); err = float(np.abs(Pq @ Rt - phis_q(q2)).max()); return Rt.T, err
inv = lambda q: q * np.array([1, -1, -1, -1.])
def cj(x): x = np.array(x, float); xi = inv(x); return lambda q: qmul(qmul(np.broadcast_to(x, q.shape), q), np.broadcast_to(xi, q.shape))
E = dict(i=[0, 1, 0, 0], j=[0, 0, 1, 0], k=[0, 0, 0, 1])
maps = {'I': lambda q: q, 'inv': inv}
for x in 'ijk': maps['c_' + x] = cj(E[x]); maps['inv.c_' + x] = (lambda f: (lambda q: inv(f(q))))(cj(E[x]))
A = {}; fiterr = {}
for k, f in maps.items(): A[k], fiterr[k] = fit(f(qs))
info = dict(psi=psi, fit_err_max=max(fiterr.values()), unitarity={k: float(np.abs(a.conj().T @ a - np.eye(d)).max()) for k, a in A.items()})
def Gmat(dirn, p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * np.fromfile(os.path.join(HERE, dirn, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
    return F
def Uh(v): x = Q.T @ v; x[npl:] *= -1j; return x          # U^* v
def U_(x): y = x.copy(); y[npl:] *= 1j; return Q @ y      # U x
def applyS(v, a, perm, cc, inverse=False):
    T = v.reshape(d, d, d, -1)
    if not inverse:
        if cc: T = T.conj()
        T = np.einsum('ia,jb,kc,abcm->ijkm', a, a, a, T, optimize=True); T = np.transpose(T, list(perm) + [3])
    else:
        T = np.transpose(T, list(np.argsort(perm)) + [3]); ai = np.linalg.inv(a); T = np.einsum('ia,jb,kc,abcm->ijkm', ai, ai, ai, T, optimize=True)
        if cc: T = T.conj()
    return T.reshape(n, -1)
V = rng.normal(size=(n, 3)) + 1j * rng.normal(size=(n, 3))
cands = [(k, p, cc) for k in A for p in itertools.permutations(range(3)) for cc in (False, True)]
W = np.concatenate([applyS(V, A[k], p, cc, inverse=True) for k, p, cc in cands], 1)     # S^-1 v
G = Gmat('data26/kod', psi); MW = U_(G @ Uh(W)); del G, W
SMv = np.concatenate([applyS(MW[:, 3 * i:3 * i + 3], A[k], p, cc) for i, (k, p, cc) in enumerate(cands)], 1); del MW
pps = dict(same=psi, pi_minus=np.pi - psi, minus=-psi, pi_plus=np.pi + psi); rows = []
G = Gmat('data26/kod', psi); MV_od = U_(G @ Uh(V)); del G
for nm, pp in pps.items():
    G = Gmat('data26/kdo', pp); MV = U_(G @ Uh(V)); del G; nv = np.linalg.norm(MV)
    for i, (k, p, cc) in enumerate(cands):
        rows.append(dict(A=k, perm=list(p), conj=cc, psi2=nm, defect=float(np.linalg.norm(SMv[:, 3 * i:3 * i + 3] - MV) / nv)))
    rows.append(dict(A='none(od vs do)', perm=[0, 1, 2], conj=False, psi2=nm, defect=float(np.linalg.norm(MV_od - MV) / nv)))
rows.sort(key=lambda r: r['defect']); info['best'] = rows[:12]; info['n_cand'] = len(rows)
r_ = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
json.dump(info, open(os.path.join(HERE, f'sym27_psi{psi:.3f}.json'), 'w'), indent=1); print(json.dumps(info, indent=0))
