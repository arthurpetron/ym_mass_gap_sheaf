"""A36 trig-2 residual diagnostic of G'(t0, 0) on the t1 = 0 edge (S = 2, c0 = 0.715, psi = pi/2; G_j from /tmp/ym35, built in A35).
Exact degree-2 cosine interpolant through t0 in {0, pi/2, pi}:  A1 = (G0 - Gpi)/2,  A0 + A2 = (G0 + Gpi)/2,  A0 - A2 = G_{pi/2}
  => A0 = ((G0+Gpi)/2 + G_{pi/2})/2,  A2 = ((G0+Gpi)/2 - G_{pi/2})/2,   G_trig2(pi/4) = A0 + A1/sqrt2  (cos(pi/2) = 0).
Residual R = G'(pi/4) - G_trig2(pi/4).  For L(t0) = L0 + L1 cos t0 (degree <= 1, reproduced exactly by the interpolant) the residual
of G' + L equals R identically; it is recomputed from the A36 best p=2 witness as a check."""
import numpy as np, scipy.linalg as sl, json, os, sys, time, resource
n = 2744; S = '/tmp/ym35'; t0 = time.time()
g = lambda j: np.fromfile(f'{S}/G{j}.bin').reshape(n, n)
def op(A): e = sl.eigvalsh(A, check_finite=False); return float(max(abs(e[0]), abs(e[-1]))), float(e[0]), float(e[-1])
G0, Gh, Gp = g(0), g(2), g(3)
A1 = 0.5 * (G0 - Gp); E = 0.5 * (G0 + Gp); del G0, Gp
A0 = 0.5 * (E + Gh); A2 = 0.5 * (E - Gh); del E, Gh
o = dict(A1_op=op(A1)[0], A2_op=op(A2)[0], A1_fro=float(np.linalg.norm(A1)), A2_fro=float(np.linalg.norm(A2)), A0_op=op(A0)[0])
T = A0 + A1 / np.sqrt(2); del A0, A1, A2
Gq = g(1); R = Gq - T; del T
o['res_op'], o['res_lmin'], o['res_lmax'] = op(R); o['res_fro'] = float(np.linalg.norm(R)); o['Gq_lmin'] = float(sl.eigvalsh(Gq, subset_by_index=[0, 0])[0])
Ld = os.environ.get('LDIR')
if Ld:   # residual of G' + L with L(t) = L0 + L1 cos t at the 4 nodes
    L0 = np.fromfile(f'{Ld}/Lbest0.bin').reshape(n, n); L1 = np.fromfile(f'{Ld}/Lbest1.bin').reshape(n, n)
    H = lambda j, t: g(j) + L0 + np.cos(t) * L1
    H0, Hh, Hp = H(0, 0.0), H(2, np.pi / 2), H(3, np.pi)
    B1 = 0.5 * (H0 - Hp); Eh = 0.5 * (H0 + Hp); del H0, Hp
    T = 0.5 * (Eh + Hh) + B1 / np.sqrt(2); del Eh, Hh, B1
    RL = H(1, np.pi / 4) - T; del T
    o['resGL_op'] = op(RL)[0]; o['resGL_fro'] = float(np.linalg.norm(RL)); o['resGL_minus_res_fro'] = float(np.linalg.norm(RL - R)); o['L_from'] = Ld
o['wall_s'] = time.time() - t0; o['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
json.dump(o, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'trig36.json'), 'w'), indent=1); print(json.dumps(o))
