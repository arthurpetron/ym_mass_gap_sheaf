"""A60 midpoint warm start: write 0.5*(A+B) for two n x n float64 files.  usage: a60_avg.py A.bin B.bin OUT.bin"""
import numpy as np, sys
a = np.fromfile(sys.argv[1], dtype=np.float64); a += np.fromfile(sys.argv[2], dtype=np.float64); a *= 0.5; a.tofile(sys.argv[3])
