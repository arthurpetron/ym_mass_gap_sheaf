"""A95 stage 2b: per-mode exact L_psi bound c_k for Zhat_k:  Zhat_k = Zh + i Za (Zh, Za Hermitian);  the (k,-k) pair 2 Re(e^{i th} Zhat_k) = 2 (cos th Zh - sin th Za);
G(psi) = PV(H(psi)) = C0 + sum_{m<=4} (A_m cos m psi + B_m sin m psi) (9-point sampling), operator Cauchy-Schwarz => 
c_k := sqrt||C0h^2 + C0a^2|| + sum_{m=1..4} sqrt||A_h^2 + B_h^2 + A_a^2 + B_a^2||  >=  sup_{th, psi} ||cos th G_h(psi) - sin th G_a(psi)||;  cF_k same with Frobenius norms (>= op).
env: MODESPEC (python list of (k0,k1)), OPMODE (all|none|auto), TAG. Output appended to /tmp/ym35/a95/sweep_<TAG>.jsonl. U(1)-false, rigorous* (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_lib import *
t00 = time.time(); TAG = os.environ.get('TAG', 'x'); OPMODE = os.environ.get('OPMODE', 'all'); OPTOL = float(os.environ.get('OPTOL', '1e-5')); OPMIN = float(os.environ.get('OPMIN', '0'))
KS = [tuple(x) for x in eval(os.environ['MODESPEC'])]; OUTF = f'{A95}/sweep_{TAG}.jsonl'
MODES = [tuple(x) for x in json.load(open(A95 + '/modes.json'))['modes']]; mdict = {k: i for i, k in enumerate(MODES)}
REPG, GG, SGN, tot = build_maps(); done = set()
if os.path.exists(OUTF): done = {tuple(json.loads(l)['k']) for l in open(OUTF)}
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
def nrm2(c): return float((c ** 2).sum())
def write_mats(c, tag):
    """expand complex coordinate array c (2, R1,R1,R1) to two real n x n files; returns paths"""
    pr = f'{A95}/tmpG_{tag}_r.bin'; pi_ = f'{A95}/tmpG_{tag}_i.bin'; expand(c[0]).tofile(pr); expand(c[1]).tofile(pi_); return pr, pi_
class HermFiles:
    def __init__(self, paths): self.p = paths; self.fr = [open(a, 'rb') for a, b in paths]; self.fi = [open(b, 'rb') for a, b in paths]; self.CH = 392; self.buf = np.empty((self.CH, n)); self.nread = 0
    def apply(self, i, v):
        vr = np.ascontiguousarray(v.real); vi = np.ascontiguousarray(v.imag); yr = np.empty(n); yi = np.empty(n)
        for r0 in range(0, n, self.CH):
            r1 = min(n, r0 + self.CH); cnt = (r1 - r0) * n; B = self.buf[:r1 - r0]
            self.fr[i].seek(r0 * n * 8); self.fr[i].readinto(memoryview(B).cast('B')); Gr_v = B @ vr; Gr_vi = B @ vi
            self.fi[i].seek(r0 * n * 8); self.fi[i].readinto(memoryview(B).cast('B')); Gi_v = B @ vi; Gi_vr = B @ vr
            yr[r0:r1] = Gr_v - Gi_v; yi[r0:r1] = Gr_vi + Gi_vr
        self.nread += 1; return yr + 1j * yi
    def close(self):
        for f in self.fr + self.fi: f.close()
def lam_sumsq(paths, tol):
    HF = HermFiles(paths); cnt = [0]
    def mv(v):
        v = np.asarray(v).ravel(); w = np.zeros(n, complex)
        for i in range(len(paths)): w += HF.apply(i, HF.apply(i, v))
        cnt[0] += 1; return w
    Op = spl.LinearOperator((n, n), matvec=mv, dtype=complex); rng = np.random.default_rng(1)
    w, V = spl.eigsh(Op, k=1, which='LA', tol=tol, ncv=24, v0=rng.standard_normal(n) + 1j * rng.standard_normal(n)); lam = float(w[0])
    r = mv(V[:, 0]) - lam * V[:, 0]; res = float(np.linalg.norm(r)); HF.close(); return lam, res, cnt[0]
for k in KS:
    if k in done: continue
    t1 = time.time(); Zk = full_zhat(k, mdict, REPG, GG, SGN); fro = float(np.linalg.norm(Zk)); Zh = 0.5 * (Zk + Zk.conj().T); Za = (Zk - Zk.conj().T) / 2j; del Zk
    Ch = fourier(cpsi(Zh)); Ca = fourier(cpsi(Za)); del Zh, Za; t2 = time.time()
    keys_m = [0] + [(t, mm) for mm in range(1, 5) for t in ('c', 's')]
    cF0 = math.sqrt(nrm2(Ch[0]) + nrm2(Ca[0])); cFm = [math.sqrt(sum(nrm2(Ch[(t, mm)]) + nrm2(Ca[(t, mm)]) for t in ('c', 's'))) for mm in range(1, 5)]
    alias = [math.sqrt(sum(nrm2(Ch[(t, mm)]) + nrm2(Ca[(t, mm)]) for t in ('c', 's'))) for mm in range(5, 9)]
    rec = dict(k=list(k), fro_Zk=fro, cF=cF0 + sum(cFm), cF_terms=[cF0] + cFm, alias_m5_8=alias, t_cpsi=round(t2 - t1, 1))
    doop = OPMODE == 'all' or (OPMODE == 'auto' and k[0] ** 2 * rec['cF'] >= OPMIN)
    if doop:
        terms = []; its = []; ress = []
        for ti in range(5):
            if ti == 0: mats = [Ch[0], Ca[0]]
            else: mm = ti; mats = [Ch[('c', mm)], Ch[('s', mm)], Ca[('c', mm)], Ca[('s', mm)]]
            paths = [write_mats(c, j) for j, c in enumerate(mats)]; lam, res, it = lam_sumsq(paths, OPTOL); terms.append(math.sqrt(max(lam, 0.0))); its.append(it); ress.append(res)
            for a, b in paths: os.remove(a); os.remove(b)
        rec.update(c_op=sum(terms), op_terms=terms, op_iters=its, op_resid=ress, t_op=round(time.time() - t2, 1))
    open(OUTF, 'a').write(json.dumps(rec) + '\n'); log('MODE', json.dumps(rec)[:600])
log('DONE')
