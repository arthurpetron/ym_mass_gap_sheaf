"""A54 sec. 2b: is t1 -> -t1 a symmetry (possibly with a psi reparametrisation)?  T-level spectra at (pi/4, +-pi/4) and G'-level spectra
of G'(psi; pi/2, -pi/4) vs G'(psi'; pi/2, pi/4) for psi' in {psi, pi/2-psi, psi-pi/2, psi+pi/2, pi-psi, -psi}.  numeric (float).  -> a54_sym2.json"""
import numpy as np, sys, os, json, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time(); sys.argv = [sys.argv[0]] + ['999']
exec(open(os.path.join(HERE, 'smooth43.py')).read().split('out = dict(')[0])
S = '/tmp/ym35/a54/'
def setpsi(p):
    global ph; ph = phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0]
def Tspec(Dd):
    T = rdr(Dd); return np.sort(np.concatenate([np.linalg.eigvalsh(T(b)) for b in range(nb)]))
out = dict(T_spec_diff_p1_vs_p10=float(np.abs(Tspec(S + 'p1') - Tspec(S + 'p10')).max())); print(out, flush=True)
def Gs(p, psi): setpsi(psi); G, *_ = Gfull(S + p); e = np.linalg.eigvalsh(G); del G; gc.collect(); return e
ps = np.pi / 8; e9 = Gs('p9', ps); cmp = {}
for name, pp in (('psi', ps), ('pi/2-psi', np.pi / 2 - ps), ('psi-pi/2', ps - np.pi / 2), ('psi+pi/2', ps + np.pi / 2), ('pi-psi', np.pi - ps), ('-psi', -ps)):
    e2 = Gs('p2', pp); cmp[name] = float(np.abs(e9 - e2).max()); print(name, cmp[name], flush=True); res(name)
out.update(psi=ps, G_spec_diff_p9_psi_vs_p2_psiprime=cmp, lmin_G_p9=float(e9[0]))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a54_sym2.json'), 'w'), indent=1); print('DONE', json.dumps(out), flush=True)
