"""A146 probe (numeric, float64): Frobenius / operator-norm ratios of the matrices behind REST, K2_tt, K4op and the A138/A139 Eg rows,
to decide which inputs can take a cheap arb Frobenius bound.  U(1)-false; numeric."""
import numpy as np, sys, os, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a140_psi_term as P
t00 = time.time(); PI = math.pi; n = P.n
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', P.rss(), 'MiB memavail', P.mem(), flush=True)
d9 = {tuple(json.loads(l)['k']): json.loads(l) for l in open('/tmp/ym35/a139/dsup.jsonl')}
d0 = {tuple(json.loads(l)['k']): json.loads(l) for l in open('/tmp/ym35/a140/dsup.jsonl')}
d4 = {tuple(json.loads(l)['k']): json.loads(l) for l in open('/tmp/ym35/a140/dsup4.jsonl')}
out = dict(dsup={}, d4={}, grid={})
for k in [(0, 2), (2, 0), (1, 2), (0, 3), (2, 1), (3, 0), (0, 4), (1, 3)]:
    A0 = P.read_mode(k, 0); P0 = P.ad(P.ad(A0)); del A0; r = dict(P0=(float(np.linalg.norm(P0)), d9[k]['P0'])); del P0
    for m, (ic, is_) in P.PAIRS.items():
        A = P.read_mode(k, ic); B = P.read_mode(k, is_); Pm, Qm = P.d2pair(A, B, m); del A, B
        r[str(m)] = (float(np.linalg.norm(Pm)), float(np.linalg.norm(Qm)), d9[k]['PQ'][str(m)]); del Pm, Qm
    K2F = r['P0'][0] + sum(math.hypot(r[str(m)][0], r[str(m)][1]) for m in P.PAIRS); r['K2_fro'] = K2F; r['K2_op'] = d9[k]['K2op']; r['ratio'] = K2F / d9[k]['K2op']
    out['dsup'][str(k)] = r; log('dsup', k, 'K2fro %.3e K2op %.3e ratio %.2f' % (K2F, d9[k]['K2op'], K2F / d9[k]['K2op']))
for k in P.AFF:
    A0 = P.read_mode(k, 0); P0 = P.ad(P.ad(A0)); del A0; X = P.ad(P.ad(P0)); del P0; r = dict(P0=float(np.linalg.norm(X))); del X
    for m, (ic, is_) in P.PAIRS.items():
        A = P.read_mode(k, ic); B = P.read_mode(k, is_); Pm, Qm = P.d2pair(A, B, m); del A, B; P4, Q4 = P.d2pair(Pm, Qm, m); del Pm, Qm
        r[str(m)] = (float(np.linalg.norm(P4)), float(np.linalg.norm(Q4))); del P4, Q4
    K4F = r['P0'] + sum(math.hypot(*r[str(m)]) for m in P.PAIRS); K4op = d0[k]['K4op'] if k == (0, 0) else d4[k]['K4op']
    r['K4_fro'] = K4F; r['K4_op'] = K4op; out['d4'][str(k)] = r; log('d4', k, 'K4fro %.3e K4op %.3e ratio %.2f' % (K4F, K4op, K4F / K4op))
json.dump(out, open('/tmp/ym35/a146/probe.json', 'w'), indent=1); log('DONE')
