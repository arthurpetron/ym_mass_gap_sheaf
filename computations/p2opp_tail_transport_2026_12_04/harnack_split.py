"""(A) Local end-tail via split domination + Harnack (NUMERIC-HP grid optimisation; each reported (alpha,beta,C1) can be re-checked in arb).
Per link: |k_>(th)| <= alpha k(th) + beta k'(th), k' = heat kernel with coefficient (w*wd)^{c(s)} (= k * k_d), and
Harnack: B(u,u) <= e^{2 L d_1(u,x)} B(x,x) (log-Lipschitz L of k, L <= 3.3028, arb), so <K'_x,Y K'_x>^{1/2} <= C1^{#links using k'} b(x),
C1 = int k_d(th) e^{L th} dmu(th).  Then sqrt(R_S^end) <= (1 + alpha + beta*C1)^4 - 1."""
import numpy as np, json
w = 0.779; L = 3.3028; SM = 40
cc = lambda s: s * (s + 2)
th = np.linspace(1e-6, np.pi - 1e-6, 40001); s2 = np.sin(th) ** 2
def chi(s): return np.sin((s + 1) * th) / np.sin(th)
CH = [chi(s) for s in range(SM + 1)]
def kern(ww, lo=0): return sum((s + 1) * ww ** cc(s) * CH[s] for s in range(lo, SM + 1))
haar = lambda F: np.trapezoid(F * s2, th) * 2 / np.pi
k = kern(w); out = {}
for S in (3, 4, 5, 6):
    kg = np.abs(kern(w, S + 1)); best = None
    for wd in np.concatenate([np.linspace(0.05, 0.99, 95)]):
        kd = kern(wd); C1 = haar(kd * np.exp(L * th)); kp = kern(w * wd)
        if kp.min() <= 0: continue
        # for given beta, alpha = max((kg - beta kp)/k, 0); scan beta
        for beta in np.geomspace(1e-7, 1, 200):
            alpha = max(float(((kg - beta * kp) / k).max()), 0.0); val = alpha + beta * C1
            if best is None or val < best[0]: best = (val, float(wd), float(beta), alpha, float(C1))
    val = best[0]; sR = (1 + val) ** 4 - 1
    out[f'S={S}'] = dict(per_link=val, wd=best[1], beta=best[2], alpha=best[3], C1=best[4], sqrtR_upper=sR,
                         rel_end_factor=2 * sR + sR ** 2, eps_pointwise=float((kg / k).max()))
    print(S, out[f'S={S}'], flush=True)
json.dump(out, open('harnack_split.json', 'w'), indent=1)
