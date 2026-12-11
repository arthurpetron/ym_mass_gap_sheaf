"""A18 step 0 (NUMERIC): find the stabiliser of the psi-line q(psi) = (sin psi, 0, cos psi, 0) inside the collective symmetry,
as operators R(a,b)^{(x)3} on the free-link feature space C^{14^3}, by testing commutation with G(psi) = X(psi) diag(sig) X(psi)^* at
two generic psi.  Candidates: q -> a q b with a in {1,i,j,k}, b in {+-1,+-i,+-j,+-k}.  Output sym18.json (residuals) and sym18.npz (R's)."""
import numpy as np, sys, os, json, resource
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [sys.argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
d = os.path.join(H, 'results/k3/ex9149'); S0 = int(np.load(os.path.join(d, 'X.npz'))['S0'])
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
U = {'1': [1, 0, 0, 0], 'i': [0, 1, 0, 0], 'j': [0, 0, 1, 0], 'k': [0, 0, 0, 1]}
rng = np.random.default_rng(3); qs = rng.normal(size=(300, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; P = phis_q(qs)
def Rmat(a, b):
    q2 = qmul(qmul(np.broadcast_to(a, qs.shape), qs), np.broadcast_to(b, qs.shape)); P2 = phis_q(q2)
    Rt, *_ = np.linalg.lstsq(P, P2, rcond=None); R = Rt.T; return R, float(np.abs(P @ R.T - P2).max())
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); del K; n = 14 ** 3
def Xof(ps):
    return np.tensordot(W, phis_q(np.array([np.sin(ps), 0, np.cos(ps), 0]))[0], axes=([S0], [0])).reshape(n, -1)
Xs = [Xof(p) for p in (0.37, 1.1)]; del W
def act(R, X):
    m = X.shape[1]; T = X.reshape(14, 14, 14, m); T = np.einsum('ia,jb,kc,abcm->ijkm', R, R, R, T, optimize=True); return T.reshape(n, m)
def gdiff(A, B):
    a = np.linalg.norm(A.conj().T @ A) ** 2; b = np.linalg.norm(B.conj().T @ B) ** 2; c = np.linalg.norm(A.conj().T @ B) ** 2
    return float(np.sqrt(max(a + b - 2 * c, 0)) / np.sqrt(a))
out = dict(S0=S0, cands={}); keep = {}
import itertools
def actp(R, X, perm, cj):
    m = X.shape[1]; T = X.reshape(14, 14, 14, m)
    if cj: T = T.conj()
    T = np.transpose(T, list(perm) + [3]); T = np.einsum('ia,jb,kc,abcm->ijkm', R, R, R, T, optimize=True); return T.reshape(n, m)
for an, a in U.items():
    for bn, b in U.items():
        for sg in (1, -1):
            R, fr = Rmat(np.array(a, float), sg * np.array(b, float))
            for perm in itertools.permutations(range(3)):
                for cj in (0, 1):
                    errs = []
                    for X in Xs:
                        Y = actp(R, X, perm, cj); errs += [gdiff(X[:, :1], Y[:, :1]), gdiff(X[:, 1:], Y[:, 1:])]
                    lab = f'{an},{"-" if sg < 0 else ""}{bn},perm{"".join(map(str, perm))},conj{cj}'
                    if max(errs) < 1e-6: keep[lab] = R; print('SYM', lab, max(errs), flush=True)
                    out['cands'][lab] = max(errs)
np.savez(os.path.join(HERE, 'sym18.npz'), **{k.replace(',', '_').replace('-', 'm'): v for k, v in keep.items()})
out['symmetries'] = list(keep); r = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(out, open(os.path.join(HERE, 'sym18.json'), 'w'), indent=1); print('SYM', list(keep), out['cpu_s'], out['maxrss_MiB'])
