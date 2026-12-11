"""A26: Theorem M transfer of a K-real multiplier from twist +a to -a: L'_{-a} = D L'_a D, D = diag(1_{n+}, -1_{n-}) (exact).
usage: mirror26.py SRC.bin DST.bin  (env BTAG for n_plus)"""
import numpy as np, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common25 import npl, n
L = np.fromfile(sys.argv[1], dtype=np.float64).reshape(n, n); L[:npl, npl:] *= -1; L[npl:, :npl] *= -1; L.tofile(sys.argv[2]); print('mirrored', sys.argv[1], '->', sys.argv[2])
