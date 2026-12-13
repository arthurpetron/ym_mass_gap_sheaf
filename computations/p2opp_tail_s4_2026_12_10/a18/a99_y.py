"""A99 Goal 1 stage 1 (a99_y.py): Hessian Y_a = d^2 Z_5 of the 5-block model Z_5 = Z_b00 + sum_{b in (+-1,+-1)} Z_b (same definitions as a97/a98 zall: Z_b00 = -(T/l0)^7 + (1+c)P0 [C0c=0.715 form], Z_b = -T_b^7/l0^7, l0 = top eigenvalue of the b00 block at the SAME x)
via 7-point central stencil (h=0.01): Y0 = d0^2 Z (direction (1,0)), Y1 = d1^2 Z (direction (0,1)), Yd = (d0+d1)^2 Z (direction (1,1)); Y01 = (Yd - Y0 - Y1)/2 = d0 d1 Z.  Scratch /tmp/ym35/a99/<TAG>/{Y0,Y1,Y01}/Y_<b>.npy.
env TAG, PX, PY (python expressions, radians).  Checks Y0 against A97/A98 Y_<b>.npy (same stencil) to 1e-13."""

import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
TAG = os.environ['TAG']; PX = eval(os.environ['XA']); PY = eval(os.environ['XB']); OUT = '/tmp/ym35/a99/' + TAG
for c in ('Y0', 'Y1', 'Y01'): os.makedirs(f'{OUT}/{c}', exist_ok=True)
H_ = 0.01; ST = [-3, -2, -1, 0, 1, 2, 3]; CW = {-3: 2.0, -2: -27.0, -1: 270.0, 0: -490.0, 1: 270.0, 2: -27.0, 3: 2.0}
DIRS = {'Y0': (1, 0), 'Y1': (0, 1), 'Yd': (1, 1)}
PTS = [(f, s, (PX + s * H_ * d[0], PY + s * H_ * d[1])) for f, d in DIRS.items() for s in ST if not (s == 0 and f != 'Y0')]
BM_, QH = stage(b00, OUT); log('staged b00'); l0 = {}; Zb = {}; Y = {f: np.zeros((BM_.m,) * 2, complex) for f in DIRS}
for f, s, x in PTS:
    T = Tof(BM_, QH, x); Z, w, l = Zb00(T); l0[(f, s)] = l
    for g in (['Y0', 'Y1', 'Yd'] if s == 0 else [f]): Y[g] += CW[s] * Z
    if s == 0: res0 = dict(l0=l, ZF=float(np.linalg.norm(Z)))
    del Z, T
l0[('Y1', 0)] = l0[('Yd', 0)] = l0[('Y0', 0)]; BM_.close(); log('b00 stencils done', res0)
def fin(Yd_): return Yd_ / (180 * H_ ** 2)
Yb = {}; norms = {}
def save(b, y0, y1, yd):
    y0, y1, yd = fin(y0), fin(y1), fin(yd); y01 = (yd - y0 - y1) / 2
    for c, y in (('Y0', y0), ('Y1', y1), ('Y01', y01)): np.save(f'{OUT}/{c}/Y_{b}.npy', y)
    norms[str(b)] = dict(key=list(map(int, keys[b])), m=sizes[b], Y0=float(np.linalg.norm(y0)), Y1=float(np.linalg.norm(y1)), Y01=float(np.linalg.norm(y01)), herm=float(np.abs(y01 - y01.conj().T).max()))
save(b00, Y['Y0'], Y['Y1'], Y['Yd']); del Y
for b in corner:
    BM_, QH = stage(b, OUT); m = sizes[b]; Yc = {f: np.zeros((m, m), complex) for f in DIRS}; zf = 0.0
    for f, s, x in PTS:
        T = Tof(BM_, QH, x); Z = -T7(T) / l0[(f, s)] ** 7
        for g in (['Y0', 'Y1', 'Yd'] if s == 0 else [f]): Yc[g] += CW[s] * Z
        if s == 0: zf = float(np.linalg.norm(Z))
        del Z, T
    BM_.close(); save(b, Yc['Y0'], Yc['Y1'], Yc['Yd']); norms[str(b)]['ZF'] = zf; del Yc; log('corner block', keys[b], json.dumps(norms[str(b)]))
# compare with A97/A98 Y0 (same stencil)
ref = {'dm': '/tmp/ym35/a97', 'Vpi0': '/tmp/ym35/a98/Vpi0', 'I1': '/tmp/ym35/a98/I1', 'mid': '/tmp/ym35/a98/mid'}.get(TAG); cmp_ = None
if ref and os.path.exists(f'{ref}/Y_{b00}.npy'):
    cmp_ = {}
    for b in [b00] + corner:
        if os.path.exists(f'{ref}/Y_{b}.npy'): a = np.load(f'{ref}/Y_{b}.npy'); c = np.load(f'{OUT}/Y0/Y_{b}.npy'); cmp_[str(b)] = float(np.abs(a - c).max())
F = lambda c: math.sqrt(sum(v[c] ** 2 for v in norms.values()))
out = dict(tag=TAG, x=[PX, PY], U1='U(1)-false', label='rigorous* (float64) FD stencil h=0.01', l0=res0['l0'], blocks=norms, F5=dict(Y0=F('Y0'), Y1=F('Y1'), Y01=F('Y01')), cmp_A98_Y0_maxabs=cmp_, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'a99_y_{TAG}.json'), 'w'), indent=1); log('DONE', json.dumps({k: v for k, v in out.items() if k != 'blocks'}))
