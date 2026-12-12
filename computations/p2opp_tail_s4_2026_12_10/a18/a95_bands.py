"""A95 shared band/orbit setup (identical to a94_fft_full.py preamble; no side effects). U(1)-false."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
C0c = 0.715; pi = math.pi; N = 304; FOUR = '/tmp/ym35/a87/four'; OUT94 = '/tmp/ym35/a94'; BW = 24; RMAX = 46
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]
GD = []
for gi, (p, e, f) in enumerate(GL):
    b, pl, sg = BM[gi][b00]; assert b == b00; GD.append((f, np.asarray(pl), np.asarray(sg, float)))
seen = np.full(m, -1); orbits = []
for i in range(m):
    if seen[i] >= 0: continue
    o = {i}; fr = [i]
    while fr:
        a = fr.pop()
        for f, pl, sg in GD:
            b = int(pl[a])
            if b not in o: o.add(b); fr.append(b)
    for a in o: seen[a] = len(orbits)
    orbits.append(sorted(o))
bands = []; cur = []
for o in orbits:
    cur += o
    if len(cur) >= BW: bands.append(sorted(cur)); cur = []
if cur: bands.append(sorted(cur))
nbands = len(bands)
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]; P_ = len(ALL)
def locmaps(bd):
    loc = {a: t for t, a in enumerate(bd)}; inv = []; sgn = []
    for f, pl, sg in GD:
        lp = np.array([loc[int(pl[a])] for a in bd]); iv = np.empty_like(lp); iv[lp] = np.arange(len(bd)); inv.append(iv); sgn.append(np.asarray(sg[bd], float))
    return inv, sgn
LM = [locmaps(bd) for bd in bands]
FWD = [[np.argsort(iv).tolist() for iv in lm[0]] for lm in LM]
def loadb(bi): return np.fromfile(f'{OUT94}/band_{bi}.bin', complex).reshape(P_, len(bands[bi]), RMAX)
def modes_upto(K): return [(a, b) for a in range(-K, K + 1) for b in range(-K, K + 1) if abs(a) + abs(b) <= K and (a + b) % 2 == 0]
