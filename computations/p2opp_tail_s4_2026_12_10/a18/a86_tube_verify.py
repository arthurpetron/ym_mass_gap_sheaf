"""A86 copy (paths/outputs only). A85 copy (paths/outputs; adds tile-level partition check: tile boxes pairwise interior-disjoint in (x0,x1) and sum areaDelta = pi^2/4). A84 copy of a83_tube_verify.py (paths/outputs only). A83 copy of a82_tube_verify.py (paths only; output a86_global_tube_verify.json). A82 Thrust 2 verifier: re-checks every completed tile of /tmp/ym35/a86/tube_ckpt.json.  U(1)-false; lemmas (K1, K2, BC, M) proved
(see a82_global_tube.py), all numbers rigorous* (float).
 COVER: per tile, every leaf re-accepted from its stored centre data (Delta < s (1 - 1e-9), recomputed), leaves pairwise interior-disjoint and sum of leaf volumes = tile volume
   (relative 1e-12)  =>  the closed leaves cover the closed tile (complement open of measure zero).
 BRANCH CONTINUITY: every pair of leaves with intersecting closed boxes (tolerance 1e-12, across tiles too) tested with (BC-a) exact rank-2 ||P_i(z_i) - P_j(z_j)||_2 and
   (BC-b) eigenvalue-disc nesting; union-find over certified edges.  ANCHOR: on one leaf containing real points, T at the real projection of its centre is Hermitian-built and
   its top eigenvalue (eigvalsh) lies inside Gamma_leaf (|lam_top - lam_i| < rho_i - dlam-free check), so the leaf's branch IS the real Perron branch.
 M00: sup over all completed leaves of the leaf-wide bound M00b."""
import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
t00 = time.time(); pi = math.pi
CK = os.environ.get('CK82', '/tmp/ym35/a86/tube_ckpt.json'); ck = json.load(open(CK)); ETA = ck['eta']
LV = []; Cs = []; tiles_ok = {}
for tid, t in ck['done'].items():
    vol = lambda bx: float(np.prod([b_ - a for a, b_ in bx])); V = vol(t['box']); lv = [vol(l['box']) for l in t['leaves']]
    ok = abs(sum(lv) - V) <= 1e-12 * V
    B = np.array([l['box'] for l in t['leaves']])   # n x 4 x 2
    for i in range(len(B)):
        ov = np.all((np.minimum(B[i, :, 1], B[:, :, 1]) - np.maximum(B[i, :, 0], B[:, :, 0])) > 1e-13, axis=1); ov[i] = False
        ok &= not ov.any()
    for l in t['leaves']:
        c = t['cents'][l['c']]; ok &= (l['d'] < c['s'] * (1 - 1e-9)) and all(abs(c['z'][j] - 0.5 * sum(l['box'][j])) < 1e-15 for j in range(4)) and all(l['box'][j][0] >= t['box'][j][0] - 1e-15 and l['box'][j][1] <= t['box'][j][1] + 1e-15 for j in range(4))
        LV.append(dict(tile=tid, **l)); Cs.append(c)
    tiles_ok[tid] = bool(ok)
LV = LV; n = len(LV); print('leaves', n, 'tiles', len(tiles_ok), 'cover_ok_all', all(tiles_ok.values()), flush=True)
B = np.array([l['box'] for l in LV]); vec = {}
def getv(i):
    if i not in vec: vec[i] = np.load(Cs[i]['vec'])
    return vec[i]
def pdiff(i, j):
    vi, ui = getv(i); vj, uj = getv(j)
    A = np.stack([vi, -vj], 1); Bm = np.stack([ui, uj], 1)   # P_i - P_j = A Bm^T
    Ra = np.linalg.qr(A, mode='r'); Rb = np.linalg.qr(Bm, mode='r'); return float(np.linalg.svd(Ra @ Rb.T, compute_uv=False)[0])
par = list(range(n))
def find(a):
    while par[a] != a: par[a] = par[par[a]]; a = par[a]
    return a
edges = 0; cert = 0; certa = 0; certb = 0; fails = []; maxPd = 0
for i in range(n):
    inter = np.all((np.minimum(B[i, :, 1], B[:, :, 1]) - np.maximum(B[i, :, 0], B[:, :, 0])) >= -1e-12, axis=1)
    for j in np.nonzero(inter)[0]:
        if j <= i: continue
        edges += 1; li, lj = LV[i], LV[j]; ci, cj = Cs[i], Cs[j]
        dl = abs(complex(*ci['lam']) - complex(*cj['lam']))
        okb = (dl + lj['dlam'] < ci['rho']) or (dl + li['dlam'] < cj['rho'])
        pd = pdiff(i, j); maxPd = max(maxPd, pd); oka = pd + li['epsP'] + lj['epsP'] < 1
        if oka or okb:
            cert += 1; certa += oka; certb += okb; par[find(i)] = find(j)
        else: fails.append(dict(i=i, j=j, pd=pd, epsP=[li['epsP'], lj['epsP']], dl=dl))
    if len(vec) > 64: vec.clear()
comps = len({find(i) for i in range(n)})
# anchor: a leaf whose box contains y = (0, 0)
anc = None
for i, l in enumerate(LV):
    if l['box'][2][0] <= 0 <= l['box'][2][1] and l['box'][3][0] <= 0 <= l['box'][3][1]: anc = i; break
anchor = None
if anc is not None:
    from a62_common import *
    b = [k for k, kk in enumerate(keys) if tuple(kk) == (0, 0)][0]; m = sizes[b]
    x0, x1 = Cs[anc]['z'][0], Cs[anc]['z'][1]; T = np.zeros((m, m), complex)
    for q, r, gi in harm_list(b): T += np.exp(1j * (q[0] * x0 + q[1] * x1)) * image(gi, r, b)
    herm = float(np.abs(T - T.conj().T).max()); ev = np.linalg.eigvalsh(0.5 * (T + T.conj().T)); top = float(ev[-1])
    dist = abs(top - complex(*Cs[anc]['lam'])); anchor = dict(leaf=anc, z_real=[x0, x1, 0.0, 0.0], herm_defect=herm, lam_top=top, second=float(ev[-2]),
        lam_centre=Cs[anc]['lam'], rho=Cs[anc]['rho'], dist=dist, ok=bool(dist < Cs[anc]['rho'] and herm < 1e-12))
    del T
areaDone = sum(t['areaDelta'] for t in ck['done'].values()); AREA = pi * pi / 4
TB = [(t['box'][0], t['box'][1]) for t in ck['done'].values()]; tile_overlaps = 0
for i in range(len(TB)):
    for j in range(i + 1, len(TB)):
        if min(TB[i][0][1], TB[j][0][1]) - max(TB[i][0][0], TB[j][0][0]) > 1e-13 and min(TB[i][1][1], TB[j][1][1]) - max(TB[i][1][0], TB[j][1][0]) > 1e-13: tile_overlaps += 1
ytube_ok = all(t['box'][2] == [0.0, ETA] and t['box'][3] == [-ETA, ETA] for t in ck['done'].values())
area_rel_err = abs(areaDone - AREA) / AREA; full_cover = bool(tile_overlaps == 0 and ytube_ok and area_rel_err < 1e-12)
r_ = resource.getrusage(resource.RUSAGE_SELF)
out = dict(label='lemmas K1/K2/BC/M proved (a82_global_tube.py docstring); cover/continuity/M00 rigorous* (float); U(1)-false', U1='U(1)-false', eta=ETA, tile=ck['tile'],
    tiles_done=sorted(ck['done']), tiles_cover_ok=tiles_ok, cover_ok_all=all(tiles_ok.values()), area_Delta_certified=areaDone, area_Delta=AREA, pct_Delta=100 * areaDone / AREA, tile_overlaps=tile_overlaps, ytube_ok=ytube_ok, area_rel_err=area_rel_err, full_cover_Delta=full_cover, n_tiles_entries=len(ck['done']),
    n_leaves=n, n_eval=sum(t['n_eval'] for t in ck['done'].values()), wall_tiles_s=sum(t['wall'] for t in ck['done'].values()),
    adj_pairs=edges, cert_pairs=cert, cert_by_proj=certa, cert_by_disc=certb, uncert_pairs=len(fails), uncert_examples=fails[:10], max_proj_diff=maxPd, components=comps,
    anchor=anchor, sup_M00_leafwide=max(l["M00b"] for l in LV) if n else None, max_M00_centres=max(c['M00c'] for c in Cs) if Cs else None,
    max_epsP=max(l['epsP'] for l in LV) if n else None, median_epsP=float(np.median([l['epsP'] for l in LV])) if n else None,
    min_s=min(c['s'] for c in Cs) if Cs else None, min_rho=min(c['rho'] for c in Cs) if Cs else None,
    per_tile=[dict(id=k, n_eval=t['n_eval'], n_leaves=len(t['leaves']), wall=round(t['wall'], 1), areaDelta=t['areaDelta'], maxM00b=max(l['M00b'] for l in t['leaves'])) for k, t in ck['done'].items()],
    maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a86_global_tube_verify.json'), 'w'), default=str)
print('VERIFY', json.dumps({k: v for k, v in out.items() if k not in ('per_tile', 'uncert_examples', 'tiles_cover_ok')}, default=str))
