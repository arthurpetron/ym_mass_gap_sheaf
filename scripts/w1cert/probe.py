import numpy as np, itertools, time
from cube import *
nets = networks(46)
def xassign(sig, tau, t0):
    out = []; X = [0]*6
    # edges checkable once both faces assigned
    chk = {}
    for e in range(12): chk.setdefault(max(edge_faces[e]), []).append(e)
    def rec(p):
        if p == 6: out.append(tuple(X)); return
        for x in range(t0 + 1):
            X[p] = x
            if all(krange(sig[e], tau[e], X[edge_faces[e][0]], X[edge_faces[e][1]]) for e in chk.get(p, [])): rec(p + 1)
    rec(0); return out
rng = np.random.default_rng(0)
for t0 in (5, 6):
    tot = 0; t = time.time(); n = 0
    for _ in range(40):
        s = nets[rng.integers(322)]; u = nets[rng.integers(322)]
        xs = xassign(s, u, t0); tot += len(xs)
        for X in xs[:50]: melem(s, u, X); n += 1
    print("t0", t0, "avg #X per pair", tot / 40, "time per melem %.2e" % ((time.time() - t) / max(n, 1)))
s = (0,)*12; print("vacuum pair #X t0=6:", len(xassign(s, s, 6)))
