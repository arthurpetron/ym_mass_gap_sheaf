"""A162 (a162_gp.py): G'(t0, t1; psi) = sym(sum_k c_k(psi) C_k) from a build25 psi-cache (env DATA25, BTAG), psi list env PSIS (python exprs),
written to env OUTP_<i>.bin for the i-th psi.  NUMERIC setup (float64).  U(1)-false."""
import numpy as np, os, sys, math, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common25 as c25
out = {}
for i, e in enumerate(os.environ['PSIS'].split(',')):
    p = float(eval(e, {'pi': math.pi, 'math': math})); G = c25.Gp(p); G = 0.5 * (G + G.T)
    f = os.environ[f'OUTP_{i}']; np.ascontiguousarray(G, dtype=np.float64).tofile(f); out[e] = dict(file=f, maxabs=float(np.abs(G).max()), lmin_G=float(np.linalg.eigvalsh(G)[0]))
    print(e, out[e], flush=True)
json.dump(out, open(os.path.join(HERE, os.environ.get('OUTJ', 'a162_gp.json')), 'w'), indent=1)
