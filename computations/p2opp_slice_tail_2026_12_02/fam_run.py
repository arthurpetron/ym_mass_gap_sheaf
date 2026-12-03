"""Run family SDPs at a static twist: for each choice of slice pair (fixed link at phi=0 + circle link) with the other two links free,
(1) sup-SDP: sup h over the family (numeric, exact if relaxation tight); (2) margin SDP at c_T and rigorous* verification.
usage: fam_run.py a b c_T tag [pairs]  (twist = (pi/2+a, pi/2+b))"""
import numpy as np, sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famsdp import *
a, b, cT, tag = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
pairs = [tuple(int(c) for c in p) for p in sys.argv[5].split(',')] if len(sys.argv) > 5 else [(2, 3), (0, 1), (1, 2), (0, 3), (0, 2), (1, 3)]
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0)
tail = (K.cut + 1e-8) * K.NORM2; res('kern')
out = dict(th=th, cT=cT, tail=tail, nmodes=int(W.shape[-1]), rows=[])
F = Fam(['free', 'free', 'circ']); print('Fam built m', F.m, 'L', F.L, 'cones', F.cones, flush=True); res('fam')
for (s1, s2) in pairs:
    free = [x for x in range(4) if x not in (s1, s2)]
    # features in increasing link order over circ+free; Fam slots must match that order
    order = sorted(free + [s2]); slots = ['circ' if x == s2 else 'free' for x in order]
    if slots != F.slots: F = Fam(slots); print('rebuilt', slots, flush=True)
    GN, GD = family_G(W, sig, tail, {s1: slice_q(0.0)}, [s2], free); n = GN.shape[0]
    off = max(np.abs(GN[np.ix_(I, J)]).max() + np.abs(GD[np.ix_(I, J)]).max() for I in F.blocks for J in F.blocks if I is not J)
    t = time.time(); sol = F.solve(-F.lin(GN), F.lin(GD), 1.0); sup_h = -sol['info']['pobj']; t1 = time.time() - t
    Gc = cT * GD - GN; t = time.time(); sol2 = F.solve(F.lin(Gc), F.trace / n, 1.0); t2 = time.time() - t
    v = verify(F, Gc, sol2, n)
    row = dict(slice_links=(s1, s2), free=free, sup_h=sup_h, st=sol['info']['status'], margin_min_g=sol2['info']['pobj'], st2=sol2['info']['status'],
               offblock=float(off), secs=(t1, t2), **{k: v[k] for k in ('lmin', 'eig_err', 'resid_F', 'g_lower')}, certified=bool(v['g_lower'] > 0))
    out['rows'].append(row); print(row, flush=True); res(str((s1, s2)))
    json.dump(out, open(f'results/fam_{tag}.json', 'w'), indent=1)
