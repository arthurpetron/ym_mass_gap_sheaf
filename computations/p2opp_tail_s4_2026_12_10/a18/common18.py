"""A18 shared helpers: real Z2xZ2 block data (build18.py output), blockwise P_V, P_V G_c(psi) evaluation, multiplier basis f_r(psi).
NUMERIC helpers; the rigorous* step is verify18.py."""
import numpy as np, os, json, resource, time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.environ.get('A18DATA', os.path.join(HERE, 'data18')); n = 14 ** 3  # A22: DATA env override (off-centre twist data)
def res(tag):
    mem = int([l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]) / 2 ** 20
    print(f'  [{tag}] cpu {time.process_time():.0f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB MemAvail {mem:.1f}GiB load {open("/proc/loadavg").read().split()[0]}', flush=True)
class Data:
    def __init__(self, c, raw=False):
        Z = np.load(os.path.join(DATA, 'basis.npz')); self.Pi1 = Z['Pi1']; self.nbs = [int(x) for x in Z['nbs']]; self.tail = float(Z['tail'])
        self.Qs = [Z[f'Q{i}'] for i in range(4)]; del Z
        self.c = c; pre = 'A' if raw else 'P'
        P0 = np.load(os.path.join(DATA, f'{pre}0.npz')); P1 = np.load(os.path.join(DATA, f'{pre}1.npz'))
        self.PG = [[c * P0[f'{k}_{b}'] + P1[f'{k}_{b}'] for b in range(4)] for k in range(9)]; del P0, P1
    def coefs(self, p): return [1.0] + [np.cos(m * p) for m in range(1, 5)] + [np.sin(m * p) for m in range(1, 5)]
    def dcoefs(self, p): return [0.0] + [-m * np.sin(m * p) for m in range(1, 5)] + [m * np.cos(m * p) for m in range(1, 5)]
    def Gc(self, p):
        w = self.coefs(p); out = [w[0] * B for B in self.PG[0]]
        for k in range(1, 9):
            for b in range(4): out[b] += w[k] * self.PG[k][b]
        return out
    def full(self, Bl):
        Mf = np.zeros((n, n))
        for Q, B in zip(self.Qs, Bl): Mf += Q @ B @ Q.T
        return Mf
    def blocks(self, Mf): return [Q.T @ Mf @ Q for Q in self.Qs]
    def PVfull(self, Mf):
        Pi1 = self.Pi1
        T = np.ascontiguousarray(Mf.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1); del Mf
        T = Pi1 @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T
        T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T
        T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)
        return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
    def PV(self, Bl): return self.blocks(self.PVfull(self.full(Bl)))
    def Pperp(self, Bl):
        P = self.PV(Bl); return [B - Pb for B, Pb in zip(Bl, P)]
def fbasis(D, pc):
    """multiplier basis for L(psi) = sum_r f_r(psi) L_r: D = 0 constant; D = 2: {1, sin(psi-pc), 1-cos(psi-pc)} (trig degree 1);
    D = 4: adds {sin 2(psi-pc), 1-cos 2(psi-pc)} (trig degree 2)."""
    fs = [lambda p: 1.0 + 0 * p]; dfs = [lambda p: 0 * p]
    for m in range(1, D // 2 + 1):
        fs += [lambda p, m=m: np.sin(m * (p - pc)), lambda p, m=m: 1 - np.cos(m * (p - pc))]
        dfs += [lambda p, m=m: m * np.cos(m * (p - pc)), lambda p, m=m: m * np.sin(m * (p - pc))]
    return fs, dfs
def lmin_blocks(Bl):
    lm = np.inf; er = 0.0
    for B in Bl:
        ev = np.linalg.eigvalsh(0.5 * (B + B.T)); lm = min(lm, float(ev[0])); er = max(er, float(10 * len(B) * np.finfo(float).eps * np.abs(ev).max()))
    return lm, er
