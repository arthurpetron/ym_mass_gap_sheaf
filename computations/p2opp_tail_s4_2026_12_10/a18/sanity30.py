"""A30 sign-convention sanity check of admm30 updates on a tiny instance: V = span{I, A_1..A_m} (symmetric, m random), n = 12.
Checks lmin(G + L_k) <= Tr(Yf G) for L_k = -(I-P_V)(G + rho U_k) in V_perp, after 1 and after many iterations (gap -> 0)."""
import numpy as np, json
rng = np.random.default_rng(30); n, m = 12, 20
A = [np.eye(n) / np.sqrt(n)]
for _ in range(m):
    X = rng.standard_normal((n, n)); A.append(X + X.T)
Bs = np.array([a.ravel() for a in A]).T; Qb, _ = np.linalg.qr(Bs)
def PV(X): return (Qb @ (Qb.T @ X.ravel())).reshape(n, n)
def aff(X):
    P = PV(X); P[np.diag_indices(n)] += (1 - np.trace(P)) / n; return P
X = rng.standard_normal((n, n)); G = 1e-3 * (X + X.T)
rho, al = 1e-3, 1.7; Z = np.eye(n) / n; U = np.zeros((n, n)); out = []
for it in range(1, 3001):
    Y = aff(Z - U - G / rho); Yh = al * Y + (1 - al) * Z; W = Yh + U; e, Q = np.linalg.eigh(W); Zn = (Q * np.maximum(e, 0)) @ Q.T; U = W - Zn; Z = Zn
    if it in (1, 10, 100, 3000):
        L = -((G + rho * U) - PV(G + rho * U)); pl = np.linalg.eigvalsh(G + L)[0]
        e0 = np.linalg.eigvalsh(Y)[0]; dl = max(0, -e0) * (1 + 1e-9) + 1e-12; Yf = (Y + dl * np.eye(n)); Yf /= np.trace(Yf); b0 = np.sum(Yf * G)
        out.append(dict(it=it, primal_lmin=pl, dual_b0=b0, gap=b0 - pl, L_PV=np.linalg.norm(PV(L)), U_max_eig=np.linalg.eigvalsh(U)[-1], weak_duality_ok=bool(pl <= b0 + 1e-15)))
print(json.dumps(out, indent=1)); json.dump(out, open('sanity30.json', 'w'), indent=1)
