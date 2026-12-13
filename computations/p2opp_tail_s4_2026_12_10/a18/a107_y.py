"""A107 (copy of a106_y.py, scratch /tmp/ym35/a107)  A106 (a105_y.py with the |b|_inf = 3 shell (12 blocks, 6 central pairs) computed explicitly and its Y_b files stored: 25-block model b00 + (+-1,+-1) + shells 2, 3; NORM=0 skips |b|_inf >= 4, whose per-shell Frobenius norms are taken from a104_y_r4.json / a105_y_s1.json / a105_y_s2.json).  A105 (a104_y.py; copy of a101_y.py): Hessian components Y0 = d0^2 Z, Y1 = d1^2 Z, Y01 = d0 d1 Z of the blocks of the 13-block model {b00} + (+-1,+-1) + {|b|_inf = 2} (same Z definitions, same 7-pt stencil h = 0.01 as A99 a99_y.py), plus Frobenius norms of the |b|_inf >= 3 blocks.
Uses the PROVED central pairing Z_{-b} = P_c Z_b^T P_c^T (A88/A99; Y_{-b} = P_c Y_b^T P_c^T): only one block per pair {b,-b} is computed; the partner Y file is written by pairing (and verified directly at E0 for (-2,0)).
l0 at the 19 stencil points: top eigenvalue of the b00 block (identical definition).  env TAG,XA,XB; NEWB=1: also b00 + the (+-1,+-1) blocks; NORM=1: ||Y||_F of |b|_inf>=3 blocks (one per pair); VERIFY=1: direct (-2,0).  Scratch /tmp/ym35/a107/<TAG>/{Y0,Y1,Y01}."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
TAG = os.environ['TAG']; PX = eval(os.environ['XA']); PY = eval(os.environ['XB']); OUT = '/tmp/ym35/a107/' + TAG
NORMONLY = os.environ.get('NORMONLY', '0') == '1'; NEWB = os.environ.get('NEWB', '0') == '1'; NORM = os.environ.get('NORM', '0') == '1'; VERIFY = os.environ.get('VERIFY', '0') == '1'
for c in ('Y0', 'Y1', 'Y01'): os.makedirs(f'{OUT}/{c}', exist_ok=True)
H_ = 0.01; ST = [-3, -2, -1, 0, 1, 2, 3]; CW = {-3: 2.0, -2: -27.0, -1: 270.0, 0: -490.0, 1: 270.0, 2: -27.0, 3: 2.0}
DIRS = {'Y0': (1, 0), 'Y1': (0, 1), 'Yd': (1, 1)}
PTS = [(f, s, (PX + s * H_ * d[0], PY + s * H_ * d[1])) for f, d in DIRS.items() for s in ST if not (s == 0 and f != 'Y0')]
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)][0]
binf = {b: max(abs(int(keys[b][0])), abs(int(keys[b][1]))) for b in range(nb)}
def Pcong(pl, sg, A):
    B = np.empty_like(A); B[np.ix_(pl, pl)] = sg[:, None] * A * sg[None, :]; return B
def fin(Yd_): return Yd_ / (180 * H_ ** 2)
def comps(y0, y1, yd): y0, y1, yd = fin(y0), fin(y1), fin(yd); return {'Y0': y0, 'Y1': y1, 'Y01': (yd - y0 - y1) / 2}
BM_, QH = stage(b00, OUT); log('staged b00'); l0 = {}; Y = {f: np.zeros((BM_.m,) * 2, complex) for f in DIRS}; m0 = BM_.m
for f, s, x in PTS:
    T = Tof(BM_, QH, x)
    if NEWB:
        Z, w, l = Zb00(T); l0[(f, s)] = l
        for g in (['Y0', 'Y1', 'Yd'] if s == 0 else [f]): Y[g] += CW[s] * Z
        del Z
    else: l0[(f, s)] = float(sl.eigh(T, eigvals_only=True, subset_by_index=[m0 - 1, m0 - 1], check_finite=False)[0])
    del T
l0[('Y1', 0)] = l0[('Yd', 0)] = l0[('Y0', 0)]; BM_.close(); log('b00 pass done l0', l0[('Y0', 0)])
norms = {}
def nrm(b, C): return dict(key=list(map(int, keys[b])), m=sizes[b], **{c: float(np.linalg.norm(C[c])) for c in C})
if NEWB:
    C = comps(Y['Y0'], Y['Y1'], Y['Yd'])
    for c in C: np.save(f'{OUT}/{c}/Y_{b00}.npy', C[c])
    norms[str(b00)] = nrm(b00, C)
del Y
if not NEWB and not NORMONLY:
    for c in ('Y0', 'Y1', 'Y01'):
        for b in [b00] + corner:
            dst = f'{OUT}/{c}/Y_{b}.npy'
            if not os.path.lexists(dst): os.symlink(f'/tmp/ym35/a99/{TAG}/{c}/Y_{b}.npy', dst)
    ref = json.load(open(os.path.join(HERE, f'a99_y_{TAG}.json'))); log('l0 vs A99', abs(ref['l0'] - l0[('Y0', 0)]))
def blockY(b):
    BMb, QHb = stage(b, OUT); m = sizes[b]; Yc = {f: np.zeros((m, m), complex) for f in DIRS}
    for f, s, x in PTS:
        T = Tof(BMb, QHb, x); Z = -T7(T) / l0[(f, s)] ** 7
        for g in (['Y0', 'Y1', 'Yd'] if s == 0 else [f]): Yc[g] += CW[s] * Z
        del Z, T
    BMb.close(); return comps(Yc['Y0'], Yc['Y1'], Yc['Yd'])
def is_rep(b): k = keys[b]; return int(k[0]) > 0 or (int(k[0]) == 0 and int(k[1]) > 0)
todo = [] if NORMONLY else ([b for b in corner if is_rep(b)] if NEWB else []) + [b for b in range(nb) if binf[b] in (2, 3) and is_rep(b)]
for b in todo:
    C = blockY(b); src, pl, sg = BM[gc][b]; assert BM[gc][src][0] == b; norms[str(b)] = nrm(b, C)
    for c in C: np.save(f'{OUT}/{c}/Y_{b}.npy', C[c]); np.save(f'{OUT}/{c}/Y_{src}.npy', Pcong(*BM[gc][src][1:], C[c].T))
    norms[str(src)] = dict(key=list(map(int, keys[src])), m=sizes[src], paired_from=int(b), **{c: norms[str(b)][c] for c in C})
    log('block', list(map(int, keys[b])), json.dumps(norms[str(b)]))
    if VERIFY and tuple(map(int, keys[b])) == (2, 0):
        Cd = blockY(src); ver = {c: float(np.abs(Cd[c] - np.load(f'{OUT}/{c}/Y_{src}.npy')).max() / np.abs(Cd[c]).max()) for c in Cd}; norms[str(src)]['direct_vs_pairing_rel'] = ver; log('VERIFY direct (-2,0) vs pairing', json.dumps(ver)); del Cd
    del C
shell = {}
if NORM:
    for b in range(nb):
        if binf[b] >= 3 and is_rep(b):
            C = blockY(b); s = binf[b]; d = shell.setdefault(s, dict(n_pairs=0, Y0=0.0, Y1=0.0, Y01=0.0)); d['n_pairs'] += 1
            for c in C: d[c] += 2 * float(np.linalg.norm(C[c])) ** 2     # x2 for the partner -b (equal Frobenius norm)
            del C
        if binf[b] >= 3 and b == max(bb for bb in range(nb) if binf[bb] == binf[b]): log('shell', binf[b], json.dumps(shell.get(binf[b])))
    ge = {c: math.sqrt(sum(d[c] for d in shell.values())) for c in ('Y0', 'Y1', 'Y01')}
    shell_F = {str(s): {c: math.sqrt(d[c]) for c in ('Y0', 'Y1', 'Y01')} for s, d in shell.items()}
CF = 0.27959
F13 = {c: math.sqrt(sum(v[c] ** 2 for v in norms.values())) for c in ('Y0', 'Y1', 'Y01')} if NEWB else None
out = dict(tag=TAG, x=[PX, PY], U1='U(1)-false', label='rigorous* (float64) FD stencil h=0.01', l0=l0[('Y0', 0)], blocks=norms, F_computed_blocks=F13,
           rest132=(dict(F_by_shell=shell_F, F_ge3=ge, cop_bound_CF_rest=dict((c, CF * ge[c]) for c in ge), CF_rest=CF) if NORM else None), wall_s=time.time() - t00, maxrss_MiB=rss())
json.dump(out, open(os.path.join(HERE, f'a107_y_{TAG}.json'), 'w'), indent=1); log('DONE', json.dumps({k: v for k, v in out.items() if k not in ('blocks',)}))
