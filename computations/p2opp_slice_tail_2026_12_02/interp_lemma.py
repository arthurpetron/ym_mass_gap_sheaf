"""Link-move interpolation lemma (rigorous given its inputs; U(1)-true): if c_k D(x) - N(x) >= beta at x, and x' moves ONE link by geodesic
eps, then with delta = eps * L_phi * (|k^{1/2} phi|^2)^{3/2}:  sqrt(D(x')) >= sqrt(D(x)) - delta,  sqrt(N(x')) <= sqrt(N(x)) + sqrt(sigma1) delta.
So N(x') <= c_t D(x') holds if  F(D) = sqrt(c_t)(sqrt(D) - delta) - sqrt(c_k D - beta) - sqrt(sigma1) delta >= 0 for all D >= beta/c_k.
Computes delta_max(c_k, beta) and the implied psi-grid size on [0, pi/2] (spacing 2 eps)."""
import numpy as np, json
Lphi = 2.268395049603837; n1 = 4.11142888505803; sig1 = 0.8479713978 ** 7; ct = 0.9178; amp = Lphi * n1 ** 1.5
def ok(delta, ck, beta):
    D = np.geomspace(beta / ck, 300, 200000); return np.all(np.sqrt(ct) * (np.sqrt(D) - delta) - np.sqrt(np.maximum(ck * D - beta, 0)) - np.sqrt(sig1) * delta >= 0)
out = []
for ck in [0.9178, 0.85, 0.80, 0.75, 0.70]:
    for beta in [0.0045, 0.01]:
        lo, hi = 0, 1
        for _ in range(60):
            m = (lo + hi) / 2; lo, hi = (m, hi) if ok(m, ck, beta) else (lo, m)
        eps = lo / amp; out.append(dict(c_k=ck, beta=beta, delta_max=lo, eps_max=eps, n_psi=int(np.ceil((np.pi / 2) / (2 * eps))) + 1 if eps > 0 else None))
        print(out[-1])
print('amp = L_phi*|k^1/2 phi|^3 =', amp, 'sigma1 =', sig1)
json.dump(dict(amp=amp, sigma1=sig1, rows=out), open('results/interp_lemma.json', 'w'), indent=1)
