"""A73 Goal 3: profile + accelerated block loop for the 2D polydisc Cauchy-FFT (A71 a71_cauchy2d.py), numeric (float) timing, U(1)-false.
Old path (A71, verbatim logic): per point Tz = file-read of each of the NQ half-harmonic B_q + 2 axpys, T7 = 4 complex zgemm, write to P.tmp, re-read, fft2.
Fast path: (1) B stack held in RAM (<= 320 MB) else point-grouped streaming (one read of each B_q per group); (2) trig sum for ALL points of a group as one
BLAS product  T_flat(P x m^2) = E(P x 2NQ-1) @ [B_0; B_q; B_q^dag]_flat  (row-chunked); (3) T^7 = 4 products (T2, T3=T2 T, T6=T3 T3, T7=T6 T) in real 3M
(Gauss) arithmetic: 3 dgemm per complex product instead of 4 real-equivalent; (4) Zm kept in RAM, fft2 directly (no P.tmp round trip) when it fits.
Non-b00 blocks only (Z = -T^7 / l0^7 with the CENTER l0 for both paths: the benchmark compares the two paths, not the Perron normalization).
usage: a73_cauchy2d_fast.py N0 N1 r blk1,blk2,...   -> a73_cauchy2d_fast.json"""
import sys, os, math, json, time
N0, N1, r0 = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); r1 = r0; BLKS = [int(x) for x in sys.argv[4].split(',')]
os.environ['DATA25'] = '/tmp/ym35/a55/kp1'; os.environ['BTAG'] = 'a55p1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
T0 = T1 = math.pi / 4 + 0.01; OUT = '/tmp/ym35/a73/fft'; os.makedirs(OUT, exist_ok=True); t00 = time.time()
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
QL = [tuple(q) for q, r_, gi_ in harm_list(0)]; QH = sorted(q for q in QL if q[0] > 0 or (q[0] == 0 and q[1] > 0))
qslot = {(0, 0): 0}; qslot.update({q: i + 1 for i, q in enumerate(QH)}); NQ = len(QH) + 1
J = [(j, k) for j in range(N0) for k in range(N1)]; partner = lambda j, k: ((-j) % N0, (-k) % N1)
reps = [p for p in J if p <= partner(*p)]; NP = len(reps)
def zt(j, k): return (r0 * np.exp(2j * np.pi * j / N0), r1 * np.exp(2j * np.pi * k / N1))
def buildB(b):
    m = sizes[b]; Bs = [None] * NQ
    for q, r, gi in harm_list(b):
        q = tuple(q)
        if q in qslot:
            s = qslot[q]; X = image(gi, r, b) * np.exp(1j * (q[0] * T0 + q[1] * T1)); Bs[s] = X if Bs[s] is None else Bs[s] + X
    return Bs
def T7_old(T): X = T @ T; X = X @ T; X = X @ X; return X @ T
def mm3(Ar, Ai, Br, Bi):
    t1 = Ar @ Br; t2 = Ai @ Bi; t3 = (Ar + Ai) @ (Br + Bi); return t1 - t2, t3 - t1 - t2
def T7_3m(T):
    Tr = np.ascontiguousarray(T.real); Ti = np.ascontiguousarray(T.imag)
    a, b_ = mm3(Tr, Ti, Tr, Ti); a, b_ = mm3(a, b_, Tr, Ti); a, b_ = mm3(a, b_, a, b_); a, b_ = mm3(a, b_, Tr, Ti); return a + 1j * b_
res = dict(N0=N0, N1=N1, r=r0, points=NP, blocks=[]); 
w0 = None
for b in BLKS:
    m = sizes[b]; rec = dict(b=b, m=m); Bs = buildB(b)
    T = Bs[0].copy()
    for q in QH: T += Bs[qslot[q]] + Bs[qslot[q]].conj().T
    T = 0.5 * (T + T.conj().T); l0 = float(np.linalg.eigvalsh(T)[-1]) if b == 0 else 2.971113825369788; del T
    # ---------- OLD path (A71 logic, file-backed B and P) ----------
    BF = open(OUT + '/B.tmp', 'w+b'); BF.truncate(NQ * m * m * 16)
    for s in range(NQ): BF.seek(s * m * m * 16); BF.write(np.ascontiguousarray(Bs[s]).tobytes())
    BF.flush()
    def Bget(s): BF.seek(s * m * m * 16); return np.frombuffer(BF.read(m * m * 16), complex).reshape(m, m)
    tt = dict(trig=0.0, t7=0.0, io=0.0, fft=0.0)
    fp = open(OUT + '/P.tmp', 'w+b'); fp.truncate(N0 * N1 * m * m * 16)
    for (j, k) in reps:
        t = time.time(); z0, z1 = zt(j, k); X = Bget(0).copy()
        for q in QH:
            Y = Bget(qslot[q]); e = np.exp(1j * (q[0] * z0 + q[1] * z1)); X += Y * e; X += Y.conj().T * (1.0 / e)
        tt['trig'] += time.time() - t; t = time.time(); Zm = T7_old(X) / (-l0 ** 7); tt['t7'] += time.time() - t; t = time.time()
        fp.seek((j * N1 + k) * m * m * 16); fp.write(np.ascontiguousarray(Zm).tobytes()); pj = partner(j, k)
        if pj != (j, k): fp.seek((pj[0] * N1 + pj[1]) * m * m * 16); fp.write(np.ascontiguousarray(Zm.conj().T).tobytes())
        tt['io'] += time.time() - t
    fp.flush(); t = time.time(); arr = np.empty((N0, N1, m, m), complex) if N0 * N1 * m * m * 16 < 3.2e8 else None
    if arr is None: rec['skip_fft_old'] = True; Yold = None
    else:
        for (j, k) in J: fp.seek((j * N1 + k) * m * m * 16); arr[j, k] = np.frombuffer(fp.read(m * m * 16), complex).reshape(m, m)
        tt['io'] += time.time() - t; t = time.time(); Yold = np.fft.fft2(arr, axes=(0, 1)) / (N0 * N1); del arr; tt['fft'] += time.time() - t
    fp.close(); BF.close(); os.remove(OUT + '/P.tmp'); os.remove(OUT + '/B.tmp'); rec['old_s'] = {k: round(v, 3) for k, v in tt.items()}; rec['old_total'] = round(sum(tt.values()), 3)
    # ---------- FAST path ----------
    tf = dict(trig=0.0, t7=0.0, fft=0.0); t = time.time()
    QF = [(0, 0)] + QH + [(-q[0], -q[1]) for q in QH]
    E = np.array([[np.exp(1j * (q[0] * zt(j, k)[0] + q[1] * zt(j, k)[1])) for q in QF] for (j, k) in reps])     # NP x (2NQ-1)
    Bst = np.empty((len(QF), m, m), complex); Bst[0] = Bs[0]
    for i, q in enumerate(QH): Bst[1 + i] = Bs[qslot[q]]; Bst[1 + len(QH) + i] = Bs[qslot[q]].conj().T
    del Bs; Bst = Bst.reshape(len(QF), m * m)
    Zall = np.empty((N0, N1, m, m), complex) if N0 * N1 * m * m * 16 < 3.2e8 else None
    G = max(1, int(1.6e8 // (16 * m * m)))
    for g0 in range(0, NP, G):
        Tg = (E[g0:g0 + G] @ Bst).reshape(-1, m, m); tf['trig'] += time.time() - t
        for ii in range(Tg.shape[0]):
            t = time.time(); Zm = T7_3m(Tg[ii]) / (-l0 ** 7); tf['t7'] += time.time() - t
            j, k = reps[g0 + ii]; pj = partner(j, k)
            if Zall is not None: Zall[j, k] = Zm; Zall[pj] = Zm.conj().T if pj != (j, k) else Zm
        del Tg; t = time.time()
    del Bst
    if Zall is not None:
        t = time.time(); Ynew = np.fft.fft2(Zall, axes=(0, 1)) / (N0 * N1); del Zall; tf['fft'] += time.time() - t
        if Yold is not None:
            sc = float(np.abs(Yold[0, 0]).max()); D = np.abs(Ynew - Yold)
            rec['max_absdiff_over_max_Zhat00'] = float(D.max() / sc)
            rec['coef_reldiff_a<=4'] = {f'{a},{c}': float(np.linalg.norm(Ynew[a, c] - Yold[a, c]) / max(np.linalg.norm(Yold[a, c]), 1e-300)) for a in range(5) for c in range(3) if a + c <= 4}
        del Ynew
    Yold = None
    rec['fast_s'] = {k: round(v, 3) for k, v in tf.items()}; rec['fast_total'] = round(sum(tf.values()), 3); rec['speedup'] = round(rec['old_total'] / rec['fast_total'], 2)
    rec['rss_MiB'] = rss(); rec['memav_MiB'] = memav(); res['blocks'].append(rec); print('BLK', json.dumps(rec), flush=True)
mb = []
for m in [196, 476, 942, 1260, 1468]:
    rng = np.random.default_rng(m); T = (rng.standard_normal((m, m)) + 1j * rng.standard_normal((m, m))) / (3 * math.sqrt(m))
    t = time.time(); Xo = T7_old(T); to = time.time() - t; t = time.time(); Xn = T7_3m(T); tn = time.time() - t
    mb.append(dict(m=m, t7_old_s=round(to, 4), t7_3m_s=round(tn, 4), ratio=round(to / tn, 3), rel=float(np.abs(Xn - Xo).max() / np.abs(Xo).max()))); print('T7', mb[-1], flush=True); del T, Xo, Xn
res['t7_microbench'] = mb
s3 = np.array([sizes[b] for b in range(len(sizes))], float) ** 3; res['sum_m3_all'] = float(s3.sum()); res['wall_s'] = time.time() - t00; res['maxrss_MiB'] = rss()
json.dump(res, open(os.path.join(HERE, 'a73_cauchy2d_fast.json'), 'w'), indent=1); print('DONE', res['wall_s'])
