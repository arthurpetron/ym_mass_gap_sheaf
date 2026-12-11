"""A45 sec. 2: smooth-vs-cut at ALL 17 nodes t0 = j pi/16 (j = 0..16) of the t1 = 0 edge (S = 2, c0 = 0.715, psi = pi/2, Thm J).
G'_smooth(t0) = kreal(P_V Phi D M(t0) D Phi^*), M = c P_0 - R (all modes, no 1e-7 cut, no tau shift) = the exact S = 2 / SP = 4 model operator
(smooth43.py Gfull, from the texb T_ex blocks at each node); G'_cut = the certified build25 family.  Per node: lmin / lmax / op of Delta = G'_smooth - G'_cut
(full eigvalsh, rigorous* float), lmin(G'_smooth + L_j) with the certified node witness.  If lmin(Delta) >= 0 at both endpoints of an interval, every
endpoint LMI G'_cut + L >= m P + Lam Q (A43/A44, rigorous* float) holds verbatim for G'_smooth (Loewner monotonicity, proved).
usage: smooth45.py [j ...] -> smooth45.json.  Scratch: none written."""
import numpy as np, sys, os, json, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time(); sys.argv = [sys.argv[0]] + ['999']
exec(open(os.path.join(HERE, 'smooth43.py')).read().split('out = dict(')[0])
JS = [int(x) for x in os.environ.get('JS', ','.join(map(str, range(17)))).split(',')]
S = '/tmp/ym35'; P43 = json.load(open(os.path.join(HERE, 'prep43.json'))); P44 = json.load(open(os.path.join(HERE, 'prep44.json')))
TX8 = {0: HERE + '/data27/tc00', 1: S + '/grid8/t1', 2: S + '/tq37', 3: S + '/grid8/t3', 4: HERE + '/data27/tch0', 5: S + '/grid8/t5', 6: S + '/grid8/t6', 7: S + '/grid8/t7', 8: HERE + '/data27/tcp0'}
def node(j):
    if j % 2 == 0: e = P43['nodes8'][str(j // 2)]; return TX8[j // 2], e['G'], e['L'], e['lmin_full']
    e = P44['nodes16'][str(j)] if str(j) in P44['nodes16'] else P43['nodes16'][str(j)]; return f'{S}/grid16/t{j}', e['G'], e['L'], e['lmin_full']
fo = os.path.join(HERE, 'smooth45.json'); out = json.load(open(fo)) if os.path.exists(fo) else dict(c=c, psi=np.pi / 2, points={})
for j in JS:
    t = time.time(); D, gp, lp, lc = node(j); G, l0, l1, lk = Gfull(D); Gc = np.fromfile(gp).reshape(n, n); Dg = G - Gc; del Gc; Dg = 0.5 * (Dg + Dg.T)
    e = np.linalg.eigvalsh(Dg); o = dict(t0=j * np.pi / 16, texb=D, Gcut=gp, lam0=l0, max_nonperron_abs_over_lam0=l1 / l0, K_leak=lk,
        delta_lmin=float(e[0]), delta_lmax=float(e[-1]), delta_op=float(max(-e[0], e[-1])), delta_fro=float(np.linalg.norm(Dg))); del Dg, e
    G += np.fromfile(lp).reshape(n, n); G = 0.5 * (G + G.T); o['lmin_smooth_plus_L'] = float(np.linalg.eigvalsh(G)[0]); o['lmin_cut_plus_L'] = lc; del G; gc.collect()
    o['wall_s'] = time.time() - t; out['points'][str(j)] = o; print('PT', j, json.dumps(o), flush=True); res(f'j{j}')
    json.dump(out, open(fo, 'w'), indent=1)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(fo, 'w'), indent=1); print('DONE', flush=True); res('end')
