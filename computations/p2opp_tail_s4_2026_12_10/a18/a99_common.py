
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', '/tmp/ym35/a70/k_p11'); os.environ.setdefault('BTAG', 'a70p11')
from a62_common import *
import scipy.linalg as sl
t00 = time.time(); C0c = 0.715
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nb = len(keys); b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; kid = {tuple(k): i for i, k in enumerate(keys)}
corner = [kid[k] for k in ((1, 1), (-1, -1), (1, -1), (-1, 1))]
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
def stage(b, OUT):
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
def Zb00(T):
    w, V = sl.eigh(T, check_finite=False); l0 = float(w[-1]); sr = (w[:-1] / l0) ** 7
    Z = -(V[:, :-1] * sr) @ V[:, :-1].conj().T + C0c * np.outer(V[:, -1], V[:, -1].conj()); return Z, w, l0
