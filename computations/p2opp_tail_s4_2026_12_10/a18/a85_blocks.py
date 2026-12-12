"""A85 bonus (a85_blocks.py): the 4 dominant non-b00 blocks (keys (+-1,+-1), m = 1260; A84 inventory) at the worst-margin leaf centres of tiles 6_0 / 7_0
(smallest certified contour margin s among accepted leaves, plus the centre nearest V_pi0 = (pi, 0)).  lam0 = stored certified-centre b00 Perron eigenvalue
(a85 tube checkpoint).  rho(T_b) by ARPACK LM (k = 2).  Labels: spectra rigorous* (float)-style ARPACK at centres only -> numeric (no leaf-wide statement); U(1)-false."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
from scipy.sparse.linalg import eigs
pi = math.pi; t00 = time.time()
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
def build(blk, z):
    mm = sizes[blk]; T = np.zeros((mm, mm), complex)
    for q, r, gi in harm_list(blk):
        A = image(gi, r, blk); T += A * np.exp(1j * (q[0] * (z[0] + 1j * z[2]) + q[1] * (z[1] + 1j * z[3]))); del A
    return T
ck = json.load(open('/tmp/ym35/a85/tube_ckpt.json'))
C = []
for tid, t in ck['done'].items():
    if tid.split('.')[0] in ('6_0', '7_0'):
        for l in t['leaves']: C.append(dict(tile=tid, **t['cents'][l['c']]))
C.sort(key=lambda c: c['s']); pick = C[:3]
near = min(C, key=lambda c: math.hypot(c['z'][0] - pi, c['z'][1]) - 1e-9 * c['z'][2])
if near not in pick: pick.append(near)
BL = [i for i, k in enumerate(keys) if tuple(abs(v) for v in k) == (1, 1)]
out = dict(label='ARPACK spectra at leaf centres (numeric); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', blocks=[[int(v) for v in keys[i]] for i in BL], m=[int(sizes[i]) for i in BL], points=[])
for c in pick:
    lam = complex(*c['lam']); rows = []
    for bb in BL:
        Tb = build(bb, c['z']); rho = float(np.max(np.abs(eigs(Tb, k=2, which='LM', return_eigenvectors=False, tol=1e-9, maxiter=20000)))); del Tb
        rows.append(dict(key=[int(v) for v in keys[bb]], rho_over_lam0=rho / abs(lam)))
    rec = dict(tile=c['tile'], z=c['z'], s=c['s'], rho_b00=c['rho'], abs_lam0=abs(lam), max_ratio=max(r['rho_over_lam0'] for r in rows), rows=rows)
    out['points'].append(rec); log('BPT', json.dumps(rec))
import resource
out.update(all_dominated=all(p['max_ratio'] < 1 for p in out['points']), max_ratio=max(p['max_ratio'] for p in out['points']), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a85_blocks.json'), 'w'), indent=1)
log('BLOCKS_DONE', out['all_dominated'], out['max_ratio'])
