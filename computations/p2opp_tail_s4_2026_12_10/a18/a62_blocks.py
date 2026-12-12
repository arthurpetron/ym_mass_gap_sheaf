"""A62 pass 1: per-(rep, block) norms of the 16 A61 rep harmonics; for every block b the exact image list of all 85 harmonics A_{q,b}
(||A_{gq}[b]|| = ||A_q[src_g(b)]||, signed permutations are orthogonal) and the per-block trig-polynomial bounds (proved given (1a) + norms):
N_b = sum_{q != 0} ||A_{q,b}||, S_i = sum |q_i| ||A_{q,b}||, S_ii = sum q_i^2 ||A_{q,b}||, S_01 = sum |q0 q1| ||A_{q,b}||, with
||.|| <= nu(.) = min(||.||_F, sqrt(||.||_1 ||.||_inf)) (rigorous* float); spectrum of A_{00,b} by eigvalsh.  -> a62_blocks.json"""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__)))
from a62_common import *
nb = len(keys); fro = np.zeros((16, nb)); l1i = np.zeros((16, nb)); e00 = []
for b in range(nb):
    for r in range(16):
        A = rep_blk(r, b); fro[r, b] = np.linalg.norm(A); l1i[r, b] = np.sqrt(np.abs(A).sum(0).max() * np.abs(A).sum(1).max())
        if r == 0: e = np.linalg.eigvalsh(0.5 * (A + A.conj().T)); e00.append((float(e[0]), float(e[-1]), float(np.abs(e).max())))
    if b % 20 == 0: print('blk', b, sizes[b], 'wall', round(time.time() - t00, 1), 'rss', rss(), flush=True)
nu = np.minimum(fro, l1i); blocks = []
for b in range(nb):
    H = harm_list(b); assert len(H) == 85
    v = [(q, float(nu[r, BM[gi][b][0]])) for q, r, gi in H]
    rec = dict(b=b, key=list(keys[b]), m=sizes[b], lmin00=e00[b][0], lmax00=e00[b][1], nrm00=e00[b][2],
               N=sum(x for q, x in v if q != (0, 0)), S0=sum(abs(q[0]) * x for q, x in v), S1=sum(abs(q[1]) * x for q, x in v),
               S00=sum(q[0] ** 2 * x for q, x in v), S11=sum(q[1] ** 2 * x for q, x in v), S01=sum(abs(q[0] * q[1]) * x for q, x in v))
    rec['sup_norm'] = rec['nrm00'] + rec['N']; rec['lmin_lb_analytic'] = rec['lmin00'] - rec['N']; blocks.append(rec)
r_ = resource.getrusage(resource.RUSAGE_SELF)
json.dump(dict(blocks=blocks, cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00), open(os.path.join(HERE, 'a62_blocks.json'), 'w'), indent=1)
print('DONE wall', time.time() - t00, 'rss', rss(), flush=True)
