"""A40: evaluate a cos-family witness L(t0) = sum_{m<P} L_m cos(m t0) (SRC/Lbest{m}.bin) at ALL 9 nodes t0 = k pi/8 of the t1 = 0 edge
(S = 2, c0 = 0.715, psi = pi/2, psi-independent by Thm J; certified cut + tau G'(t0, 0) from joint35.py (k = 0,2,4,8) and chain40a.sh (k = 1,3,5,6,7)).
Full eigvalsh (LAPACK, all eigenvalues) of G'_k + L(t_k) at every node: RIGOROUS* (float) lower bounds once ||P_V L_m|| ~ 0 (reported by the joint re-checks).
D2=1: also the node second differences ||G'_{k+1} - 2 G'_k + G'_{k-1}||_op / (pi/8)^2, k = 1..7 (NUMERIC edge profile of ||d^2 G'/dt0^2||).
usage: eval40.py SRC P TAG  -> eval40_<TAG>.json.  Nothing binary written."""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, res
SRC, P, TAG = sys.argv[1], int(sys.argv[2]), sys.argv[3]; t00 = time.time(); SCR = '/tmp/ym35'
TW = [k * np.pi / 8 for k in range(9)]
GP = {0: f'{SCR}/G0.bin', 2: f'{SCR}/G1.bin', 4: f'{SCR}/G2.bin', 8: f'{SCR}/G3.bin'}; GP.update({k: f'{SCR}/grid8/G{k}.bin' for k in (1, 3, 5, 6, 7)})
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
out = dict(src=SRC, P=P, twists=TW, in_sample={'A39': [0, 2, 4, 8]}, G_files=GP)
lm, low5, lmG = [], [], []
for k, t in enumerate(TW):
    S = ld(GP[k]); lmG.append(float(np.linalg.eigvalsh(S)[0]) if os.environ.get('GLMIN') == '1' else None)
    for m in range(P):
        cm = np.cos(m * t)
        if abs(cm) > 1e-15: S += cm * ld(f'{SRC}/Lbest{m}.bin')
    e = np.linalg.eigvalsh(S); lm.append(float(e[0])); low5.append([float(x) for x in e[:5]]); del S, e
    print('node', k, round(t, 6), lm[-1], round(time.time() - t00, 1), flush=True)
out.update(lmin_full=lm, low5=low5, lmin_G_alone=lmG, min_lmin=min(lm), argmin_k=int(np.argmin(lm)))
res('witness')
if os.environ.get('D2') == '1':
    h = np.pi / 8; d2 = []; d1 = []
    for k in range(1, 8):
        A = ld(GP[k + 1]); A += ld(GP[k - 1]); A -= 2 * ld(GP[k]); d2.append(op(A) / h ** 2); del A
        print('d2', k, d2[-1], flush=True)
    for k in range(8):
        A = ld(GP[k + 1]); A -= ld(GP[k]); d1.append(op(A) / h); del A
    out['node_second_diff_op'] = d2; out['node_first_diff_op'] = d1
    out['note_d2'] = 'NUMERIC: ||G_{k+1}-2G_k+G_{k-1}||_op/h^2 = average of G\'\' against the hat kernel on [t_{k-1}, t_{k+1}] (h = pi/8), not a sup; cut+tau jitter ~1e-8/h^2 ~ 7e-8'
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'eval40_{TAG}.json'), 'w'), indent=1); print('DONE', json.dumps(dict(lmin=lm, d2=out.get('node_second_diff_op'))), flush=True); res('end')
