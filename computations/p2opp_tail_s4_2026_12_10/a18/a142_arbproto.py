"""A142 (a142_arbproto.py): cost prototype for the arb upgrade of float64 Cholesky certificates (python-flint arb).  U(1)-false.
Certificate form (proved): if A - mu I = L L^T + E with L the float Cholesky factor and E enclosed in arb, then A - mu I >= -||E||_2 I >= -||E||_F I,
so lam_min(A) >= mu - ||E||_F rigorously (rigorous (arb), given A's entries as exact binary64 inputs).  Timed on synthetic SPD matrices of size m
(spectrum mimicking a thin-margin PP block) and extrapolated by m^3; prints flint arb_mat methods available."""
import numpy as np, time, json, os, sys, resource, flint
from flint import arb_mat, arb, ctx
HERE = os.path.dirname(os.path.abspath(__file__)); out = os.path.join(HERE, 'a142_arbproto.json'); ctx.prec = 53
J = dict(flint_version=flint.__version__, arb_mat_methods=[x for x in dir(arb_mat) if not x.startswith('_')]); rng = np.random.default_rng(0)
for m in [int(x) for x in sys.argv[1].split(',')]:
    Qm, _ = np.linalg.qr(rng.normal(size=(m, m))); ev = np.concatenate([[1e-7], np.geomspace(1e-6, 1e-2, m - 1)]); A = (Qm * ev) @ Qm.T; A = 0.5 * (A + A.T)
    mu = 0.5e-7; t = time.time(); L = np.linalg.cholesky(A - mu * np.eye(m)); tf = time.time() - t
    t = time.time(); Aa = arb_mat(A.tolist()); La = arb_mat(L.tolist()); tconv = time.time() - t
    t = time.time(); E = Aa - La * La.transpose(); tmul = time.time() - t
    for i in range(m): E[i, i] -= arb(mu)
    t = time.time(); fro2 = arb(0)
    for i in range(m):
        for j in range(m): fro2 += E[i, j] ** 2
    fro = fro2.sqrt(); tn = time.time() - t
    J[str(m)] = dict(t_float_chol=tf, t_arb_convert=tconv, t_arb_matmul=tmul, t_arb_fro=tn, E_fro_upper=float(fro.mid()) + float(fro.rad()), fro_str=fro.str(5), lam_min_lb=mu - float(fro.mid()) - float(fro.rad()),
                     certified=bool((arb(mu) - fro) > 0), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
    print(m, J[str(m)], flush=True)
json.dump(J, open(out, 'w'), indent=1); print('DONE', flush=True)
