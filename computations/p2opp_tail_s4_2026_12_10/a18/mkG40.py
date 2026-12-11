"""A40: certified G'(t0, 0) from a build25 K-real build (cut + tau, exactly as joint35.py builds /tmp/ym35/G{j}.bin): G = sym(Gp(psi = pi/2)).
usage (env DATA25, BTAG): mkG40.py OUTFILE.  Raw float64 n x n written to OUTFILE (under /tmp/ym35, NOT committed).  NUMERIC setup (float)."""
import numpy as np, sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import common25 as c25
G = c25.Gp(np.pi / 2); G = 0.5 * (G + G.T); np.ascontiguousarray(G, dtype=np.float64).tofile(sys.argv[1]); print('wrote', sys.argv[1], float(np.abs(G).max())); c25.res('end')
