"""Default-flag reproduction: kern.Kern (with model flag, P2OPP_MODEL unset) vs the committed kern.py (HEAD) -- modes must be bit-identical."""
import numpy as np, sys, os, json, hashlib, importlib.util
assert 'P2OPP_MODEL' not in os.environ
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
import kern as KN
spec = importlib.util.spec_from_file_location('kern_orig', '/tmp/kern_orig_1205.py'); KO = importlib.util.module_from_spec(spec); spec.loader.exec_module(KO)
th = [(np.pi / 2, np.pi / 2)] * 7
a = KN.Kern(th, cut=1e-7); b = KO.Kern(th, cut=1e-7)
def h(K):
    m = hashlib.sha256()
    for key, I, U, s, W in K.modes: m.update(repr(key).encode()); m.update(U.tobytes()); m.update(s.tobytes())
    return m.hexdigest()
out = dict(model=KN.MODEL, s0_new=float(a.s0), s0_orig=float(b.s0), nmodes=[a.nmodes, b.nmodes], sha_new=h(a), sha_orig=h(b), bit_identical=h(a) == h(b) and a.s0 == b.s0 and a.NORM2 == b.NORM2)
print(out); json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'repro_check.json'), 'w'), indent=1)
