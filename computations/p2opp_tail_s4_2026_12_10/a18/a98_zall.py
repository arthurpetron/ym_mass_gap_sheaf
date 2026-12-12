"""A98 Goal 3 stage 1 (a98_zall.py, copy of a97_zall.py with env JX,JY grid point (x=2 pi j/304), DIRN derivative direction, A98TAG): exact-point diagnostic of Z at dm = p_c = (pi/4 + 0.02, pi/4 + 0.02) over ALL 145 blocks (A74 definition) vs the b00 block only (A87/A94-A96 definition).
Z_b(x) = (1+c) P - T^7/l0^7 for b00 (= c v0 v0^+ - sum_{j>=1} (w_j/w_0)^7 v_j v_j^+), Z_b = - T_b^7 / l0^7 for b != b00 with l0 = top eigenvalue of the b00 block at the SAME x (A74 lines 'Zc = -X/l0**7', zc2 += ... over ALL blocks).
d0^2 Z at p_c by the 7-point central stencil along x0 (h = 0.01; error ~ h^6/560 f^(8)); stored per block as Y_b = d0^2 Z_b(p_c) in /tmp/ym35/a97/Y_<b>.npy (scratch).
Prints: ||Z||_F(all blocks), ||Z00||_F, per-block-group norms; ||d0^2 Z||_F(all), (b00).  A74 reference values: ||Zc||_F = 0.7908306439606405, ||d0^2 Z||_F = 2 ||Zhat_20||_F / r^2 = 0.759613 (r = 0.02)."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', '/tmp/ym35/a70/k_p11'); os.environ.setdefault('BTAG', 'a70p11')
from a62_common import *
import scipy.linalg as sl
t00 = time.time(); TAGP = os.environ['A98TAG']; OUT = '/tmp/ym35/a98/' + TAGP; os.makedirs(OUT, exist_ok=True); C0c = 0.715
PX = 2 * math.pi * int(os.environ['JX']) / 304; PY = 2 * math.pi * int(os.environ['JY']) / 304; DIRN = int(os.environ.get('DIRN', '0'))
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nb = len(keys); b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]
H_ = 0.01; ST = [-3, -2, -1, 0, 1, 2, 3]; CW = {-3: 2.0, -2: -27.0, -1: 270.0, 0: -490.0, 1: 270.0, 2: -27.0, 3: 2.0}; XS = [((PX + s * H_, PY) if DIRN == 0 else (PX, PY + s * H_)) for s in ST]
def T7(T): X = T @ T; X = X @ T; X = X @ X; return X @ T
class Slots:
    def __init__(self, fn, NS, m):
        self.m = m; self.NS = NS; self.fn = fn; self.ram = NS * m * m * 16 <= 1.5e8
        if self.ram: self.a = np.zeros((NS, m, m), complex)
        else: self.f = open(fn, 'w+b'); self.f.truncate(NS * m * m * 16)
    def get(self, s):
        if self.ram: return self.a[s]
        self.f.seek(s * self.m * self.m * 16); return np.frombuffer(self.f.read(self.m * self.m * 16), complex).reshape(self.m, self.m)
    def put(self, s, X):
        if self.ram: self.a[s] = X
        else: self.f.seek(s * self.m * self.m * 16); self.f.write(np.ascontiguousarray(X, dtype=complex).tobytes())
    def close(self):
        if not self.ram: self.f.close(); os.remove(self.fn)
def stage(b):
    HL = harm_list(b); m = sizes[b]; QL = [tuple(q) for q, r, gi in HL]; QH = sorted(set(q for q in QL if q[0] > 0 or (q[0] == 0 and q[1] > 0))); slot = {(0, 0): 0}; slot.update({q: i + 1 for i, q in enumerate(QH)})
    NS = len(QH) + 1; fn = f'{OUT}/B_{b}.tmp'; BM_ = Slots(fn, NS, m); done = set()
    for q, r, gi in HL:
        q = tuple(q)
        if q in slot:
            A = image(gi, r, b); s = slot[q]
            if s in done: BM_.put(s, BM_.get(s) + A)
            else: BM_.put(s, A); done.add(s)
            del A
    assert len(done) == NS and set(QL) == set((-q[0], -q[1]) for q in QL); return BM_, QH
def Tof(BM_, QH, x):
    m = BM_.m; U = np.zeros((m, m), complex)
    for i, q in enumerate(QH): U += np.exp(1j * (q[0] * x[0] + q[1] * x[1])) * BM_.get(i + 1)
    T = BM_.get(0) + U + U.conj().T; return 0.5 * (T + T.conj().T)
res = dict(per_block={}); Zc2_all = 0.0; Zc2_00 = 0.0; Y2_all = 0.0; Y2_00 = 0.0
# ---- b00 first: top eigenpairs at the 7 stencil points ----
BM_, QH = stage(b00); log('staged b00'); l0s = {}; Y00 = np.zeros((BM_.m,) * 2, complex)
for s, x in zip(ST, XS):
    T = Tof(BM_, QH, x); w, V = sl.eigh(T, check_finite=False); l0 = float(w[-1]); l0s[s] = l0; sr = (w[:-1] / l0) ** 7
    Z = -(V[:, :-1] * sr) @ V[:, :-1].conj().T + C0c * np.outer(V[:, -1], V[:, -1].conj()); del V
    Y00 += CW[s] * Z
    if s == 0:
        Zc00 = Z.copy(); res['l0_pc'] = l0; res['l1_pc'] = float(w[-2]); res['wmin_pc'] = float(w[0]); res['ZF_b00_pc'] = float(np.linalg.norm(Z)); np.save(OUT + '/Zc_%d.npy' % b00, Z.astype(np.complex128))
    del Z, T
    log('b00 stencil', s, 'l0', l0)
Y00 /= (180 * H_ ** 2); np.save(OUT + '/Y_%d.npy' % b00, Y00); Zc2_00 = res['ZF_b00_pc'] ** 2; Zc2_all = Zc2_00; Y2_00 = float(np.linalg.norm(Y00)) ** 2; Y2_all = Y2_00
res['per_block'][str(b00)] = dict(m=sizes[b00], ZF=res['ZF_b00_pc'], YF=math.sqrt(Y2_00)); del Y00, Zc00; BM_.close()
log('b00 done: ||Z00||_F', res['ZF_b00_pc'], '||d0^2 Z00||_F(FD)', math.sqrt(Y2_00))
# ---- other blocks ----
for b in range(nb):
    if b == b00: continue
    m = sizes[b]; BM_, QH = stage(b); Y = np.zeros((m, m), complex); zf = 0.0
    for s, x in zip(ST, XS):
        T = Tof(BM_, QH, x); Z = -T7(T) / l0s[s] ** 7; Y += CW[s] * Z
        if s == 0: zf = float(np.linalg.norm(Z))
        del Z, T
    Y /= (180 * H_ ** 2); np.save(OUT + '/Y_%d.npy' % b, Y); yf = float(np.linalg.norm(Y)); Zc2_all += zf ** 2; Y2_all += yf ** 2
    res['per_block'][str(b)] = dict(m=m, ZF=zf, YF=yf); BM_.close(); del BM_, Y
    if m >= 500 or b % 20 == 0: log('block', b, keys[b], m, 'ZF', zf, 'YF', yf)
res.update(point=[PX, PY], dirn=DIRN, ZF_all_pc=math.sqrt(Zc2_all), ZF_b00_pc=math.sqrt(Zc2_00), d0sqZF_all_FD=math.sqrt(Y2_all), d0sqZF_b00_FD=math.sqrt(Y2_00), A74_ZcF=0.7908306439606405, A74_d0sq_F=2 * 0.00015192266996338514 / 0.02 ** 2,
           A87_grid_dm_ZF=0.7150101129268379, A96_H00_pc_F=0.6498, h=H_, l0s={str(k): v for k, v in l0s.items()})
json.dump(res, open(os.path.join(HERE, 'a98_zall_' + TAGP + '.json'), 'w'), indent=1); log('DONE', json.dumps({k: v for k, v in res.items() if k not in ('per_block', 'l0s')}))
