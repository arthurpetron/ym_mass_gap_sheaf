"""A35 sanity: joint ADMM (joint35core) on 20x20 toys, p = 1, 2, 3, J = 4 twists; checks weak duality primal <= dual to 1e-15
and the dual-feasibility residuals of Yf, and compares p=J=1 extraction to the A30 formula."""
import numpy as np, json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from joint35core import Joint
rng = np.random.default_rng(35); n = 20; k = 60
Bs = [np.eye(n)] + [(lambda A: A + A.T)(rng.standard_normal((n, n))) for _ in range(k - 1)]
E = []
for B in Bs:                                   # Gram-Schmidt in Frobenius inner product; E[0] = I/sqrt(n)
    for e in E: B = B - np.sum(B * e) * e
    E.append(B / np.linalg.norm(B))
E = np.array(E)
def PV(X): return np.tensordot(np.tensordot(E, X, axes=([1, 2], [0, 1])), E, axes=(0, 0))
class DS:
    def __init__(s): s.d = {}
    def get(s, k): return s.d[k].copy()
    def put(s, k, v): s.d[k] = np.array(v, copy=True)
ts = [0, np.pi / 4, np.pi / 2, np.pi]; out = {}
base = (lambda A: (A + A.T) / 2)(rng.standard_normal((n, n))); dG = [(lambda A: (A + A.T) / 2)(rng.standard_normal((n, n))) for _ in range(2)]
for p in (1, 2, 3):
    Phi = np.array([[np.cos(m * t) for m in range(p)] for t in ts]); st = DS()
    for j, t in enumerate(ts): st.put(f'G{j}', 0.05 * base + 0.3 * np.cos(t) * dG[0] + 0.2 * np.sin(t) * dG[1])
    jt = Joint(st, PV, Phi, n, log=lambda r: None); jt.init([np.zeros((n, n))] * p, rho=0.1)
    R = jt.run(budget=20, every=5, stop_p=1e9, stop_d=-1e9, rhomin=1e-3, rhomax=10) if False else None
    import time; t0 = time.time(); res = []; best = None
    for it in range(1, 401):
        r = jt.step(check=(it % 20 == 0)); jt._last = (r['rp'], r['rd'])
        if it % 20 == 0:
            pl, _ = jt.primal(); r['primal_lmin'] = pl
            for m in range(p): st.put(f'Lbest{m}', st.get(f'Lcur{m}'))
            for j in range(4): st.put(f'Ybest{j}', st.get(f'Ycur{j}'))
            o = jt.recheck(r['delta']); res.append(dict(it=it, primal=o['primal_full'], dual=o['dual_full'], gap=o['dual_full'] - o['primal_full'], Yf_lmin=o['Yf_lmin'], Yf_Qres=max(o['Yf_Qres_fro']), L_PV=max(o['L_PV_fro'])))
        if it % 5 == 0: jt.balance()
    viol = max(r['primal'] - r['dual'] for r in res)
    out[f'p{p}'] = dict(final=res[-1], max_primal_minus_dual=viol, weak_duality_ok=bool(viol <= 1e-15), first=res[0])
    print(p, json.dumps(out[f'p{p}']))
# p = J = 1 extraction equals the A30 formula
st = DS(); G = 0.05 * base; st.put('G0', G); jt = Joint(st, PV, np.ones((1, 1)), n, log=lambda r: None); jt.init([np.zeros((n, n))], rho=0.1)
for _ in range(7): jt.step()
jt.primal(); U = st.get('U0'); X = G + jt.rho * U; La30 = -(X - PV(X))
out['p1_J1_vs_A30_formula'] = float(np.abs(st.get('Lcur0') - 0.5 * (La30 + La30.T)).max()); print(out['p1_J1_vs_A30_formula'])
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sanity35.json'), 'w'), indent=1)
