
"""NUMERIC check that the COINCIDENT configurations are the worst for the depth-1 edge block and the depth-2 end block (S=3,4).
edge:  R_e = |int A(v) k_>(v^-1 u) B(u)| / int A k B,   A = prod_{i<=3} k(a_i^-1 v), B = prod_{i<=3} k(b_i^-1 u)
end2:  R_2 = |int k_>(u) prod_{i<=3} (K B_i)(u) du| / int k(u) prod (K B_i)(u) du,  B_i = 3-kernel products (x = e)."""
import sys; sys.path.insert(0, '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10')
import numpy as np, json, time, resource
from vtx_common import quad
w = 0.779
def kser(x, lo, hi):
    a = np.ones_like(x); b = 2*x; out = np.zeros_like(x)
    for s in range(0, hi+1):
        if s == 0: Us = a
        elif s == 1: Us = b
        else:
            a, b = b, 2*x*b - a; Us = b
        if s >= lo: out += (s+1) * w**(s*(s+2)) * Us
    return out
SM = 10
U, Wt = quad(21, 21, 42); N = len(Wt)
rng = np.random.default_rng(5)
def rnd(): v = rng.normal(size=4); return v/np.linalg.norm(v)
def prod3(C): return np.prod([kser(U@c, 0, SM) for c in C], 0)
def conv(f, lo):          # (K_lo f)(v) on grid, K_lo kernel = sum_{s>=lo}
    out = np.empty(N)
    for i in range(0, N, 400):
        G = U[i:i+400] @ U.T
        out[i:i+400] = kser(G, lo, SM) @ (Wt*f)
    return out
c0 = np.array([1., 0, 0, 0])
res = {}
t = time.time()
for S in (3, 4):
    # edge
    vals = []
    configs = []
    for j in range(24):
        sc = [0.0, 0.05, 0.15, 0.4, 1.0, 3.0][j % 6]
        a = c0; b = -c0 if j % 12 < 6 else rnd()
        A = [a + sc*rnd() for _ in range(3)]; B = [b + sc*rnd() for _ in range(3)]
        A = [x/np.linalg.norm(x) for x in A]; B = [x/np.linalg.norm(x) for x in B]
        fA, fB = prod3(A), prod3(B)
        num = np.sum(Wt*fA*conv(fB, S+1)); den = np.sum(Wt*fA*conv(fB, 0))
        vals.append((abs(num/den), sc, float(np.dot(a, b))))
    vals.sort(key=lambda z: -z[0])
    res[f'edge_S{S}'] = vals[:6]; print('edge S', S, 'top:', vals[:4], 'time', round(time.time()-t), flush=True)
    # end2
    vals2 = []
    for j in range(18):
        sc = [0.0, 0.05, 0.15, 0.4, 1.0, 3.0][j % 6]
        base = -c0 if j < 12 else rnd()
        gs = []
        for i in range(3):
            ci = base + (sc*rnd() if j >= 6 or i == 0 else 0)
            Bi = [ci/np.linalg.norm(ci) + sc*rnd() for _ in range(3)]; Bi = [x/np.linalg.norm(x) for x in Bi]
            gs.append(conv(prod3(Bi), 0))
        phi = np.prod(gs, 0); x0 = U@c0
        num = np.sum(Wt*kser(x0, S+1, SM)*phi); den = np.sum(Wt*kser(x0, 0, SM)*phi)
        vals2.append((abs(num/den), sc))
    vals2.sort(key=lambda z: -z[0])
    res[f'end2_S{S}'] = vals2[:6]; print('end2 S', S, 'top:', vals2[:4], 'time', round(time.time()-t), flush=True)
print('maxrss MiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024)
json.dump(res, open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/block_check.json', 'w'), indent=1)
