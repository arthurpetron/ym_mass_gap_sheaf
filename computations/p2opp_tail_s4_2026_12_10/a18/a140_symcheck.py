"""A140 (a140_symcheck.py): numeric spot-check that the A112/A113 period-pi identity and the A114 Theorem R reflection hold for G'_poly itself, on the A130 9-psi
accumulator (Taylor coefficients c_k, k = (0,0), (0,1), (1,0)), at psi outside [pi/2, pi].  U(1)-false.  numeric (float64).
Accumulator frame: G_k(psi) = Wp^T Gh_k(psi) Wp, so a feature-space conjugation U acts as Ut = Wp^T U Wp.
(i)  period pi:  G_k(psi + pi) = Ut G_k(psi) Ut^T with U = U'(pi) = kop(u_left(pi));
(ii) Theorem R:  G_k(pi - psi) = Mt G_k(psi) Mt^T with M_- = kop(u_adi()).  Both identities are linear, so they pass to every Taylor coefficient of G'_poly."""
import numpy as np, sys, os, json, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
exec(open(os.path.join(HERE, 'a140_psi_term.py')).read().split("if __name__")[0])
from a114_lib import kop, u_left, u_adi
def Gat(k, psi):
    G = np.zeros((n, n))
    for i, f in enumerate(FR):
        c = 1.0 if f == 0 else (math.cos(f * psi) if 'cos' in MO[i] else math.sin(f * psi)); G += c * read_mode(k, i)
    return G
ev = np.load(f'{AD}/ev.npy'); P = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{AD}/W.bin').reshape(n, n)[:, P]
out = dict(addendum=140, tag='U(1)-false; numeric (float64)', rows=[])
for nm, mk, op in (('period_pi', lambda: kop(u_left(PI)[0])[0], lambda p: p + PI), ('theorem_R', lambda: kop(u_adi()[0])[0], lambda p: PI - p)):
    U = mk(); Ut = W.T @ U @ W; del U; out[nm + '_orth_defect'] = float(np.abs(Ut.T @ Ut - np.eye(n)).max())
    for k in ((0, 0), (0, 1), (1, 0)):
        for psi in (0.3, 1.1, 2.0, 4.0, 5.5):
            A = Gat(k, psi); B = Gat(k, op(psi)); X = Ut @ A @ Ut.T; d1 = float(np.linalg.norm(B - X) / np.linalg.norm(B)); X2 = Ut.T @ A @ Ut; d2 = float(np.linalg.norm(B - X2) / np.linalg.norm(B))
            out['rows'].append(dict(map=nm, k=list(k), psi=psi, rel_defect=min(d1, d2), side='U G U^T' if d1 <= d2 else 'U^T G U', normF=float(np.linalg.norm(B)))); log(out['rows'][-1])
            del A, B, X, X2
    del Ut
json.dump(out, open(os.path.join(HERE, 'a140_symcheck.json'), 'w'), indent=1); log('done')
