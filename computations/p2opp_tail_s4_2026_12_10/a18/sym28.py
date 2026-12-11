"""A28 goal 3: psi-transport at t1 = 0 (mod pi).  q(psi) = sin psi + j cos psi = q(0) e^{-j psi} = e^{-j psi} q(0): the pinned link moves along a j-U(1) coset.
Search U(psi) = u1 (x) u2 (x) u3 over the free links, u in {I, L_h, L_h^-1, R_h, R_h^-1, C_h, C_h^-1} (h = e^{j psi}; L_h f = f(h^-1 g), R_h f = f(g h), C_h f = f(h^-1 g h)),
for U G(psi) U^* = G(0) on random probes; then full-matrix checks at several psi, [Ad u, Pi1] (=> [U, P_V] and U V_perp U^* = V_perp), [U, K], realness of U' = U_K^* U U_K,
and a control at a twist with t1 != 0 (mod pi).  usage: sym28.py DATADIR:BTAG[,DATADIR:BTAG...]   NUMERIC (float) support for the algebraic proof in A28."""
import numpy as np, sys, os, json, resource, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); sys.path.insert(0, HERE)
sets = [s.split(':') for s in sys.argv[1].split(',')]; os.environ['DATA25'] = sets[0][0]; os.environ['BTAG'] = sets[0][1]
from common25 import Q, npl, n, Pi1
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']; from common import phis_q; sys.argv = argv
d = 14; info = dict(sets=sets, rows=[])
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
inv = lambda q: q * np.array([1, -1, -1, -1.])
rng = np.random.default_rng(3); qs = rng.normal(size=(400, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
def fit(fun):
    Mt, *_ = np.linalg.lstsq(Pq, phis_q(fun(qs)), rcond=None); err = float(np.abs(Pq @ Mt - phis_q(fun(qs))).max()); return Mt.T, err
def ops(psi):
    h = np.broadcast_to(np.array([np.cos(psi), 0, np.sin(psi), 0]), qs.shape); hi = inv(h)
    F = dict(I=lambda q: q, L=lambda q: qmul(hi, q), Li=lambda q: qmul(h, q), R=lambda q: qmul(q, h), Ri=lambda q: qmul(q, hi), C=lambda q: qmul(qmul(hi, q), h), Ci=lambda q: qmul(qmul(h, q), hi))
    out = {}; e = 0.0
    for k, f in F.items(): M, er = fit(f); out[k] = M; e = max(e, er)
    return out, e
jj = np.array([0, 0, 1., 0]); R1t, *_ = np.linalg.lstsq(Pq, phis_q(qmul(qmul(np.broadcast_to(jj, qs.shape), qs), np.broadcast_to(inv(jj), qs.shape))), rcond=None); R1 = R1t.T
def loadC(D, k): return np.fromfile(os.path.join(D, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
def coefs(p): return [1.0] + [np.cos(m * p) for m in range(1, 5)] + [np.sin(m * p) for m in range(1, 5)]
def Gpk(D, p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * loadC(D, k)
    return F
def toC(Gk):   # U_K G' U_K^*, U_K = Q diag(1, i)
    Qc = Q.astype(np.complex128); Qc[:, npl:] *= 1j; return Qc @ Gk @ Qc.conj().T
def apply3(us, v): T = v.reshape(d, d, d); T = np.einsum('ia,ajk->ijk', us[0], T); T = np.einsum('jb,ibk->ijk', us[1], T); T = np.einsum('kc,ijc->ijk', us[2], T); return T.reshape(-1)
def rmv(M, v): return M @ v.real + 1j * (M @ v.imag)
QT = np.ascontiguousarray(Q.T)
def mv(Gk, v):  # (U_K G' U_K^*) v
    w = rmv(QT, v); w[npl:] *= -1j; w = rmv(Gk, w); w[npl:] *= 1j; return rmv(Q, w)
v = rng.normal(size=n) + 1j * rng.normal(size=n)
for D, B in sets:
    row = dict(dir=D, btag=B); ps = 0.8; O, fe = ops(ps); row['fit_err'] = fe
    Gs = Gpk(D, ps); G0 = Gpk(D, 0.0); g0v = mv(G0, v); nrm = np.linalg.norm(g0v); res_ = []
    for combo in (itertools.product(O.keys(), repeat=3) if B == sets[0][1] else [('Li','Li','Li'), ('R','R','R'), ('I','I','I'), ('L','L','L'), ('Ri','Ri','Ri'), ('C','C','C')]):
        us = [O[k] for k in combo]; w = apply3([u.conj().T for u in us], v); w = mv(Gs, w); w = apply3(us, w); res_.append((float(np.linalg.norm(w - g0v) / nrm), combo))
    print('combos done', flush=True); res_.sort(); row['best8'] = [[r, '-'.join(c)] for r, c in res_[:8]]; row['identity_defect'] = [r for r, c in res_ if c == ('I', 'I', 'I')][0]; print(B, row['best8'][:4], row['identity_defect'], flush=True)
    best = res_[0][1]; row['best'] = '-'.join(best); del Gs
    if True:
        chk = []; vs = [rng.normal(size=n) + 1j * rng.normal(size=n) for _ in range(4)]
        for p in (0.3, 0.8, 1.317, np.pi / 2, 2.5, 4.0):
            O, _ = ops(p); us = [O[k] for k in best]; Gk = Gpk(D, p); e = 0.0
            for vv in vs:
                ref = mv(G0, vv); w = apply3(us, mv(Gk, apply3([u.conj().T for u in us], vv))); e = max(e, float(np.linalg.norm(w - ref) / np.linalg.norm(ref)))
            del Gk; chk.append(dict(psi=p, rel_probe_defect=e)); print(chk[-1], flush=True)
        row['probe_checks_4vec'] = chk
        O, _ = ops(1.1); us = [O[k] for k in best]
        row['u_unitary'] = float(max(np.abs(u.conj().T @ u - np.eye(d)).max() for u in us))
        row['AdU_Pi1_comm'] = float(max(np.abs(np.kron(u, u.conj()) @ Pi1 @ np.kron(u, u.conj()).conj().T - Pi1).max() for u in us))
        row['u_R1_conj_comm (K)'] = float(max(np.abs(R1 @ u.conj() @ np.linalg.inv(R1) - u).max() for u in us))
        row['u_R1_comm'] = float(max(np.abs(R1 @ u - u @ R1).max() for u in us)); row['u_imag_max'] = float(max(np.abs(u.imag).max() for u in us))
        # U(psi) group law / frequencies
        Oa, _ = ops(0.37); Ob, _ = ops(0.81); Oc, _ = ops(1.18); row['group_law'] = float(max(np.abs(Oa[k] @ Ob[k] - Oc[k]).max() for k in best))
    info['rows'].append(row); del G0
r_ = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
json.dump(info, open(os.path.join(HERE, 'sym28.json'), 'w'), indent=1); print(json.dumps(info)[:3000])

