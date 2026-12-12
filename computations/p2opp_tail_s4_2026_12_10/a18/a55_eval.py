"""A55: interior psi-structure at p4 = (pi/2, pi/2), p2 = (pi/2, pi/4), p1 = (pi/4, pi/4) from the exact build25 psi-Fourier coefficients (m <= 4).
For psi in {0, pi/8, pi/4, 3pi/8, pi/2}: lambda_min(G'(psi) + L) (lowest eigenpair, LAPACK evr) for a list of existing multipliers (A18-A22 centre windows, A41 edge nodes,
A55 re-solves when present), psi-harmonic op norms, sup_psi ||d^2_psi G'||_op <= sum m^2 (||A_m|| + ||C_m||), and the apex test psi -> pi/2 - psi (full spectra).
usage: a55_eval.py OUTJSON [extra L files as name=path ...].  rigorous* (float) pointwise / numeric.  Env none (sets DATA25 per point)."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource, importlib
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); t00 = time.time()
os.environ['DATA25'] = '/tmp/ym35/a55/kp4'; os.environ['BTAG'] = 'a55p4'
import common25 as c25
n = c25.n; PS = [0.0, np.pi / 8, np.pi / 4, 3 * np.pi / 8, np.pi / 2]
LS = {'c:w715_75': 'c:w715_75', 'c:cb3_81_1335': 'c:cb3_81_1335', 'c:a3_14865': 'c:a3_14865', 'edge_L(pi/2,0)': 'f:/tmp/ym35/node41/k4/L.bin', 'edge_L(pi/4,0)': 'f:/tmp/ym35/node41/k2/L.bin'}
for a in sys.argv[2:]: k, v = a.split('='); LS[k] = 'f:' + v
def getL(s): return c25.loadL(s) if s.startswith('c:') else np.fromfile(s[2:]).reshape(n, n)
Lm = {k: getL(v) for k, v in LS.items()}
out = dict(psis=PS, multipliers=LS, points={})
for p in ('p4', 'p2', 'p1'):
    c25.DATA25 = f'/tmp/ym35/a55/k{p}'; B = json.load(open(os.path.join(HERE, f'build25_a55{p}.json'))); nk = B['nk']
    harm = dict(m0=nk[0], **{f'm{m}': [nk[m], nk[4 + m]] for m in range(1, 5)}, alias_m5_8=B['alias_fro_m5_8_cos_sin'], offgrid_rel=B['offgrid_recon_rel'])
    M1 = sum(m * (nk[m] + nk[4 + m]) for m in range(1, 5)); M2 = sum(m * m * (nk[m] + nk[4 + m]) for m in range(1, 5))
    o = dict(harmonics_op=harm, dpsi_op_bound=M1, d2psi_op_bound=M2, rows=[])
    for ps in PS:
        G = c25.Gp(ps); G = 0.5 * (G + G.T); row = dict(psi=ps)
        row['lmin_G'] = float(sl.eigh(G, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
        for k, L in Lm.items(): row[k] = float(sl.eigh(G + L, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
        o['rows'].append(row); print(p, json.dumps(row), flush=True); del G
    if p == 'p4':
        e1 = np.linalg.eigvalsh(c25.Gp(np.pi / 8)); e2 = np.linalg.eigvalsh(c25.Gp(3 * np.pi / 8)); e3 = np.linalg.eigvalsh(c25.Gp(-np.pi / 8)); e4 = np.linalg.eigvalsh(c25.Gp(7 * np.pi / 8))
        o['apex_spec_diff'] = {'pi/8 vs 3pi/8 (psi->pi/2-psi)': float(np.abs(e1 - e2).max()), 'pi/8 vs -pi/8': float(np.abs(e1 - e3).max()), 'pi/8 vs 7pi/8': float(np.abs(e1 - e4).max()), 'op_G': float(np.abs(e1).max())}
        print('APEX', json.dumps(o['apex_spec_diff']), flush=True)
    out['points'][p] = o; json.dump(out, open(sys.argv[1], 'w'), indent=1); c25.res(p)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00); json.dump(out, open(sys.argv[1], 'w'), indent=1); print('DONE')
