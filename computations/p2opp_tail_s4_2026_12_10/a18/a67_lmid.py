"""A67: linear interpolant of two saved K-real multipliers, L_mid = (1-s) L_a + s L_b (s from argv, default 1/2); P_V is t-independent (Pi1^(x)3 in the fixed
data18 K-real basis), so L_mid is admissible whenever L_a, L_b are.  usage: a67_lmid.py La.bin Lb.bin OUT.bin [s] -> prints ||L_b - L_a||_F / ||L_a||_F.  numeric (float)"""
import numpy as np, sys, json
a = np.fromfile(sys.argv[1]); b = np.fromfile(sys.argv[2]); s = float(sys.argv[4]) if len(sys.argv) > 4 else 0.5
((1 - s) * a + s * b).tofile(sys.argv[3])
print(json.dumps(dict(La=sys.argv[1], Lb=sys.argv[2], s=s, La_fro=float(np.linalg.norm(a)), Lb_fro=float(np.linalg.norm(b)), dL_fro=float(np.linalg.norm(b - a)), rel_dL=float(np.linalg.norm(b - a) / np.linalg.norm(a)))))
