"""A37: where does the slow cosine decay of G'(t0, 0) (||A2||/||A1|| = 0.72, A36) come from?  Same exact 3-node cos-interpolant
(t0 in {0, pi/2, pi}: A1 = (X0 - Xpi)/2, A2 = ((X0 + Xpi)/2 - X_{pi/2})/2) applied to X = T_ex (all charge blocks), and, on the Perron block (0,0),
to P_0 and |T|^7/lam0^7; plus lam0(t0) and the Perron gap at the nodes.  T_ex(t0) is an exact trig polynomial of degree <= 6 in t0 (mgap.py phase
e^{i t0 (2a - t)}, t <= 6; proved by construction).  NUMERIC (float); writes fourier37.json."""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
keys = BL.keys; nb = len(keys); b00 = keys.index((0, 0))
def rdr(D, row=1):
    off = np.load(os.path.join(D, 'texb_SP4_off.npy')); tot = int(off[-1]); f = open(os.path.join(D, 'texb_SP4.bin'), 'rb')
    def g(b):
        m = len(BL.BLK[keys[b]]); f.seek((row * tot + int(off[b])) * 16); A = np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy(); return 0.5 * (A + A.conj().T)
    return g
R = [rdr(os.path.join(HERE, 'data27', k)) for k in ('tc00', 'tch0', 'tcp0')]
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
a1f = a2f = 0.0; a1o = a2o = 0.0; out = {}
for b in range(nb):
    X0, Xh, Xp = (r(b) for r in R); A1 = 0.5 * (X0 - Xp); A2 = 0.5 * (0.5 * (X0 + Xp) - Xh)
    a1f += np.linalg.norm(A1) ** 2; a2f += np.linalg.norm(A2) ** 2; a1o = max(a1o, op(A1)); a2o = max(a2o, op(A2))
    if b == b00:
        sp = []; Ms = []
        for X in (X0, Xh, Xp):
            lam, V = np.linalg.eigh(X); l0 = lam[-1]; sp.append(dict(lam0=float(l0), gap=float(l0 - lam[-2]), lam1_over_lam0=float(lam[-2] / l0)))
            Ms.append((np.outer(V[:, -1], V[:, -1].conj()), (V * (np.abs(lam) ** 7 / l0 ** 7)) @ V.conj().T, X / l0))
        out['perron_nodes'] = sp
        for i, nm in enumerate(('P0', 'absT7_over_lam07', 'T_over_lam0')):
            B1 = 0.5 * (Ms[0][i] - Ms[2][i]); B2 = 0.5 * (0.5 * (Ms[0][i] + Ms[2][i]) - Ms[1][i])
            out[f'perron_{nm}'] = dict(A1_op=op(B1), A2_op=op(B2), ratio_op=op(B2) / op(B1), A1_fro=float(np.linalg.norm(B1)), A2_fro=float(np.linalg.norm(B2)))
        l = [s['lam0'] for s in sp]; out['lam0_A1'] = 0.5 * (l[0] - l[2]); out['lam0_A2'] = 0.5 * (0.5 * (l[0] + l[2]) - l[1])
out['T_all_blocks'] = dict(A1_op=a1o, A2_op=a2o, ratio_op=a2o / a1o, A1_fro=float(np.sqrt(a1f)), A2_fro=float(np.sqrt(a2f)), ratio_fro=float(np.sqrt(a2f / a1f)))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'fourier37.json'), 'w'), indent=1); print(json.dumps(out))
