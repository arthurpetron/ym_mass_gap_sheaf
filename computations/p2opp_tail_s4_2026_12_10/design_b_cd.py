"""Coordinate-descent design of b knots (float, design aid only; certificates are checked in arb by rig_block.py).
usage: design_b_cd.py S km sgn N gamma_lo gamma_hi nbisect [init_knots]"""
import numpy as np, sys, time, resource
src = open('design_b_block.py').read().split('lo=float')[0].replace("N=int(sys.argv[6]) if len(sys.argv)>6 else 2048", "N=int(sys.argv[4])")
exec(src)
lo, hi, nb = float(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7])
def cd(g, x):
    x = x.copy(); cur = a0(g, x); grid = np.unique(np.concatenate([[0], g*np.logspace(-3, 0.5, 29), x[j:j+1]*np.array([0.5,0.7,0.85,1.15,1.4,2.0]) if False else []]))
    for sweep in range(6):
        imp = False
        for j in range(len(x)):
            bestv, bestx = cur, x[j]
            for val in grid:
                x[j] = val; v = a0(g, x)
                if v > bestv: bestv, bestx = v, val
            x[j] = bestx
            if bestv > cur + 1e-15: imp = True; cur = bestv
        if not imp: break
    return cur, x
x = np.array([float(t) for t in sys.argv[8].split(',')]) if len(sys.argv) > 8 else np.zeros(NK+1)
for it in range(nb):
    g = (lo+hi)/2; v, xx = cd(g, x)
    if v > 0: hi = g; x = xx
    else: lo = g
    print(S, km, sgn, 'gam %.5e a0 %.3e' % (g, v), flush=True)
print('RESULT', S, km, sgn, 'gamma_float_design <= %.5e' % hi, 'knots', ','.join('%.3g' % b for b in x), 'cpu %.0fs rss %dMiB' % (time.process_time(), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024))
