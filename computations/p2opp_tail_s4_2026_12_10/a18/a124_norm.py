"""A124 (a124_norm.py): (1) Pi1 cb-norm bound via Choi split + Haagerup; (2) per-block real-centred Taylor norm bounds ||T_b(z)|| on the closed polydisc-box
|Re w_j| <= rho, |Im w_j| <= rho (w = z - t*), one cell centred at t* (h = rho, r = sqrt(2) rho):  ||T_b(t* + u)|| <= ||A|| + r(||D0|| + ||D1||) + s2 + e3,
s2 = r^2/2 (||D00|| + 2||D01|| + ||D11||), e3 = sum_k nb_k (e^{|k|_1 r} - 1 - |k|_1 r - (|k|_1 r)^2/2), nb_k = min(Frobenius, sqrt(||.||_1 ||.||_inf)) >= ||T_k||_op.
A, Dj, Djl: exact 85-term Fourier sums at real t* (Hermitian; norms by eigvalsh).  (3) M(rho) via the op-norm chain ||G|| <= ||PV||_{op->op} ||M||_op,
||M||_op <= ||S||^2 max_b ||F_b|| + tau/n, ||PV||_{op->op} <= ||Pi1||_cb^3.  rigorous* (float64).  U(1)-false.
Usage: a124_norm.py keys_json   (list of block keys to Taylor-bound; others keep the A123 crude bound)"""
import numpy as np, os, sys, json, math, time, resource, scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); TK = '/tmp/ym35/a121/Tk'; PI = math.pi; t00 = time.time(); JL = '/tmp/ym35/a124/norm.jsonl'
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
# (1) Pi1 cb bound
d = 14; Pi1 = np.load(os.path.join(HERE, 'data18', 'basis.npz'))['Pi1']
J = np.zeros((d * d, d * d), complex)
for i in range(d):
    for j in range(d):
        E = np.zeros((d, d)); E[i, j] = 1; J[i*d:(i+1)*d, j*d:(j+1)*d] = (Pi1 @ E.reshape(-1)).reshape(d, d)
J = 0.5 * (J + J.conj().T); w, V = np.linalg.eigh(J)
Jm = (V[:, w < 0] * (-w[w < 0])) @ V[:, w < 0].conj().T; Jp = (V[:, w > 0] * w[w > 0]) @ V[:, w > 0].conj().T
tr1 = lambda X: np.einsum('ikil->kl', X.reshape(d, d, d, d))
PhiP_I = tr1(Jp); PhiM_I = tr1(Jm)
cb = float(np.linalg.eigvalsh(0.5 * ((PhiP_I + PhiM_I) + (PhiP_I + PhiM_I).conj().T))[-1])
cbinfo = dict(choi_min=float(w.min()), choi_neg_count=int((w < -1e-12).sum()), unital_err=float(np.abs(PhiP_I - PhiM_I - np.eye(d)).max()), Pi1_cb_ub=cb * (1 + 1e-12), PV_op_ub=(cb * (1 + 1e-12)) ** 3,
              PhiM_I_norm=float(np.linalg.eigvalsh(0.5 * (PhiM_I + PhiM_I.conj().T))[-1]))
print('CB', json.dumps(cbinfo), flush=True)
# (2) per-block Taylor norms
keys = [tuple(k) for k in json.load(open(sys.argv[1]))]
ts = (3 * PI / 4 + PI / 128, PI / 128); RHOS = (PI / 32, PI / 24)
done = set()
if os.path.exists(JL):
    for l in open(JL): done.add(tuple(json.loads(l)['key']))
def nb(X): return min(float(np.linalg.norm(X)), math.sqrt(float(np.abs(X).sum(0).max()) * float(np.abs(X).sum(1).max())))
def hn(X): e = sl.eigvalsh(0.5 * (X + X.conj().T)); return float(max(abs(e[0]), abs(e[-1])))
for key in keys:
    if key in done: continue
    tb = time.time(); fs = [f for f in os.listdir(TK) if f.startswith(f'b{key[0]}_{key[1]}_T_')]
    half = [tuple(int(x) for x in f[:-4].split('_T_')[1].split('_')) for f in fs]
    M = None; nbk = []
    for f, k in zip(fs, half):
        X = np.fromfile(os.path.join(TK, f), dtype=np.complex128); m = int(round(math.sqrt(X.size))); X = X.reshape(m, m)
        if M is None: M = {nm: np.zeros((m, m), complex) for nm in ('A', 'D0', 'D1', 'D00', 'D01', 'D11')}
        v = nb(X); nbk.append((k, v))
        if k != (0, 0): nbk.append(((-k[0], -k[1]), v))
        for kk, Y in ((k, X),) + ((((-k[0], -k[1]), X.conj().T),) if k != (0, 0) else ()):
            ph = np.exp(1j * (kk[0] * ts[0] + kk[1] * ts[1]))
            for nm, wt in (('A', 1), ('D0', 1j * kk[0]), ('D1', 1j * kk[1]), ('D00', -kk[0] * kk[0]), ('D01', -kk[0] * kk[1]), ('D11', -kk[1] * kk[1])):
                if wt != 0: M[nm] += (wt * ph) * Y
        del X, Y
    assert len(nbk) == 85, (key, len(nbk))
    nr = {nm: hn(X) for nm, X in M.items()}; del M
    rec = dict(key=list(key), m=m, norms=nr, sum_nb=sum(v for _, v in nbk))
    for rho in RHOS:
        r = math.sqrt(2) * rho
        e3 = sum(v * (math.exp((abs(k[0]) + abs(k[1])) * r) - 1 - (abs(k[0]) + abs(k[1])) * r - ((abs(k[0]) + abs(k[1])) * r) ** 2 / 2) for k, v in nbk)
        s2 = r * r / 2 * (nr['D00'] + 2 * nr['D01'] + nr['D11'])
        rec[f'Tub_{rho:.5f}'] = nr['A'] + r * (nr['D0'] + nr['D1']) + s2 + e3; rec[f'e3_{rho:.5f}'] = e3; rec[f's2_{rho:.5f}'] = s2
    rec.update(wall=time.time() - tb, rss=rss(), memavail=mem())
    open(JL, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
print('DONE', round(time.time() - t00), 'rss', rss(), flush=True)
