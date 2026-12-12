"""A96 common helpers: exact Fourier-in-psi c_F / c_op for a Hermitian (or general) matrix Y via A95 library; copied lam_sumsq/HermFiles from a95_sweep.py. U(1)-false, rigorous* (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_lib import *
A96 = '/tmp/ym35/a96'; os.makedirs(A96, exist_ok=True)
PTS = {'V00': (0, 0), 'Vpi0': (152, 0), 'I1': (76, 38), 'E0': (114, 0), 'Ea': (114, 38), 'dm': (39, 39), 'mid': (95, 19)}
if os.environ.get('PTSET') == '2': PTS = {'Ssw_Vpi0': (0, 152), 'Ssw_I1': (38, 76), 'Ssw_E0': (0, 114), 'Ssw_Ea': (38, 114), 'Ssw_mid': (19, 95)}
if os.environ.get('PTSET') == '3': PTS = {'pc': (0.8053981633974483 * 304 / (2 * math.pi), 0.8053981633974483 * 304 / (2 * math.pi)), 'p1': (38, 38), 'q40': (40, 40)}
def pt_x(j): return (2 * math.pi * j[0] / N, 2 * math.pi * j[1] / N)
def nrm2(c): return float((c ** 2).sum())
def write_mats(c, tag):
    pr = f'{A96}/tmpG_{tag}_r.bin'; pi_ = f'{A96}/tmpG_{tag}_i.bin'; expand(c[0]).tofile(pr); expand(c[1]).tofile(pi_); return pr, pi_
class HermFiles:
    def __init__(self, paths): self.p = paths; self.fr = [open(a, 'rb') for a, b in paths]; self.fi = [open(b, 'rb') for a, b in paths]; self.CH = 392; self.buf = np.empty((self.CH, n))
    def apply(self, i, v):
        vr = np.ascontiguousarray(v.real); vi = np.ascontiguousarray(v.imag); yr = np.empty(n); yi = np.empty(n)
        for r0 in range(0, n, self.CH):
            r1 = min(n, r0 + self.CH); B = self.buf[:r1 - r0]
            self.fr[i].seek(r0 * n * 8); self.fr[i].readinto(memoryview(B).cast('B')); Gr_v = B @ vr; Gr_vi = B @ vi
            self.fi[i].seek(r0 * n * 8); self.fi[i].readinto(memoryview(B).cast('B')); Gi_v = B @ vi; Gi_vr = B @ vr
            yr[r0:r1] = Gr_v - Gi_v; yi[r0:r1] = Gr_vi + Gi_vr
        return yr + 1j * yi
    def close(self):
        for f in self.fr + self.fi: f.close()
def lam_sumsq(paths, tol=1e-5):
    HF = HermFiles(paths)
    def mv(v):
        v = np.asarray(v).ravel(); w = np.zeros(n, complex)
        for i in range(len(paths)): w += HF.apply(i, HF.apply(i, v))
        return w
    Op = spl.LinearOperator((n, n), matvec=mv, dtype=complex); rng = np.random.default_rng(1)
    w, V = spl.eigsh(Op, k=1, which='LA', tol=tol, ncv=24, v0=rng.standard_normal(n) + 1j * rng.standard_normal(n)); lam = float(w[0])
    res = float(np.linalg.norm(mv(V[:, 0]) - lam * V[:, 0])); HF.close(); return lam, res
def cF_cop(Y, do_op=True):
    """Y Hermitian m x m complex: returns dict cF, c_op, fro, alias"""
    fro = float(np.linalg.norm(Y)); Ch = fourier(cpsi(Y)); rec = dict(fro=fro)
    cF0 = math.sqrt(nrm2(Ch[0])); cFm = [math.sqrt(sum(nrm2(Ch[(t, mm)]) for t in ('c', 's'))) for mm in range(1, 5)]
    rec['cF'] = cF0 + sum(cFm); rec['alias'] = [math.sqrt(sum(nrm2(Ch[(t, mm)]) for t in ('c', 's'))) for mm in range(5, 9)]
    if do_op:
        terms = []
        for ti in range(5):
            mats = [Ch[0]] if ti == 0 else [Ch[('c', ti)], Ch[('s', ti)]]
            paths = [write_mats(c, j) for j, c in enumerate(mats)]; lam, res = lam_sumsq(paths); terms.append(math.sqrt(max(lam, 0.0)))
            for a, b in paths: os.remove(a); os.remove(b)
        rec['c_op'] = sum(terms); rec['op_terms'] = terms
    return rec
