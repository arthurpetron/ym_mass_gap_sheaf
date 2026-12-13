"""A124 step 1 (a124_pv.py): structure of Pi1 / PV.  Checks Choi PSD (CP), unital, trace preserving; Russo-Dye => ||Pi1||_{op->op} = ||Pi1(I)|| = 1; tensor product of unital CP maps is unital CP => ||PV(X)||_op <= ||X||_op.  U(1)-false."""
import numpy as np, json, os, resource
HERE = '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18'
Pi1 = np.load(os.path.join(HERE, 'data18', 'basis.npz'))['Pi1']; d = 14
print('Pi1', Pi1.shape, Pi1.dtype, 'rank', round(float(np.trace(Pi1).real), 6))
Phi = lambda X: (Pi1 @ X.reshape(-1)).reshape(d, d)
J = np.zeros((d * d, d * d), dtype=complex)
for i in range(d):
    for j in range(d):
        E = np.zeros((d, d)); E[i, j] = 1; J[i*d:(i+1)*d, j*d:(j+1)*d] = Phi(E)   # J = sum E_ij (x) Phi(E_ij), block (i,j)
# reorder to E_ij (x) Phi(E_ij): rows (i,k) cols (j,l) -> entry Phi(E_ij)[k,l]
Jc = np.zeros((d*d, d*d), dtype=complex)
for i in range(d):
    for j in range(d):
        E = np.zeros((d, d)); E[i, j] = 1; P = Phi(E)
        Jc[i*d:(i+1)*d, j*d:(j+1)*d] = P
ev = np.linalg.eigvalsh((Jc + Jc.conj().T) / 2)
herm = float(np.abs(Jc - Jc.conj().T).max())
I = np.eye(d); PI_ = Phi(I)
# trace preservation: tr Phi(E_ij) = delta_ij
tp = max(abs(np.trace(Phi(np.eye(d)[:, [i]] @ np.eye(d)[[j], :])) - (i == j)) for i in range(d) for j in range(d))
# adjoint-preserving?
rng = np.random.default_rng(0); X = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
adj = float(np.abs(Phi(X.conj().T) - Phi(X).conj().T).max())
# random op-norm ratio test (sanity)
rat = 0.0
for _ in range(2000):
    X = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d)); X = X if _ % 2 else X + X.conj().T
    rat = max(rat, np.linalg.norm(Phi(X), 2) / np.linalg.norm(X, 2))
# image algebra check: is range a *-algebra? (conditional expectation)
out = dict(rank=float(np.trace(Pi1).real), choi_herm_err=herm, choi_min_eig=float(ev.min()), choi_max_eig=float(ev.max()), choi_rank=int((ev > 1e-10).sum()),
           unital_err=float(np.abs(PI_ - I).max()), tp_err=float(tp), adjoint_err=adj, max_rand_op_ratio=float(rat),
           maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
print(json.dumps(out)); json.dump(out, open(os.path.join(HERE, 'a124_pv.json'), 'w'), indent=1)
