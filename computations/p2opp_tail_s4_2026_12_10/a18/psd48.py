"""A48 sec. 1: certified lambda_min(T_ex(t0,0)) >= -eps on ALL of [0, pi] (t1 = 0), eps = 0.03, from the exact harmonic blocks A_q (A47, /tmp/ym35/a47/Aq.bin).
Per charge block b: sup_{|t-s|<=d} ||T_b(t) - T_b(s)|| <= Delta_b(d) = sum_{q=1..6} 4 sin(q d/2) ||A_{q,b}||_op (proved; A_{-q} = A_q^*).
(i) blocks/intervals with Tmin_b(t_m) - Delta_b(h/2) >= -eps: done from the A47 midpoint eigvalsh (blk.jsonl).
(ii) remaining (block, I_j): cover I_j by K equal sub-intervals of half-width d with Delta_b(d) <= 0.9 eps and certify
     T_b(t_k) + (eps - Delta_b(d) - 1e-10) I > 0 by Cholesky (rigorous* float); on failure the sub-interval is halved (recursive).
Then for every t in [0, pi]: lmin(T(t)) >= -eps.  Also ||E||_op <= ||W||^2 * 2 eps^7 * sqrt(N_neg) / lam0_lo^7 per interval (A47 sec. 2 lemma).
-> a48_psd.json.  Scratch: none."""
import numpy as np, json, os, time, resource, math
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
EPS = float(os.environ.get('EPS', '0.03')); h = math.pi / 16; tm = (np.arange(16) + 0.5) * h
off = np.load(HERE + '/data27/tc00/texb_SP4_off.npy'); tot = int(off[-1])
B = [json.loads(l) for l in open('/tmp/ym35/a47/blk.jsonl')]; B.sort(key=lambda x: x['b'])
A47 = json.load(open(HERE + '/a47.json'))
def Dl(b, d): return sum(4 * math.sin(q * d / 2) * B[b]['nA'][q] for q in range(1, 7))
F = open('/tmp/ym35/a47/Aq.bin', 'rb')
def load(b):
    m = B[b]['m']; A = []
    for q in range(7):
        F.seek((q * tot + int(off[b])) * 16); A.append(np.frombuffer(F.read(m * m * 16), np.complex128).reshape(m, m))
    return A
def ev(A, t):
    X = A[0].astype(complex)
    for q in range(1, 7): z = A[q] * np.exp(1j * q * t); X = X + z + z.conj().T
    return 0.5 * (X + X.conj().T)
work = {}
for b in range(len(B)):
    for j in range(16):
        if B[b]['mids'][j]['Tmin'] - Dl(b, h / 2) < -EPS: work.setdefault(b, []).append(j)
print('work blocks', len(work), 'pairs', sum(len(v) for v in work.values()), flush=True)
nchol = 0; nfail = 0; per_iv = {j: dict(pairs=0, subpts=0, worst_margin=1e9) for j in range(16)}; blocks = []
for b, js in work.items():
    tb = time.time(); A = load(b); m = B[b]['m']; I = np.eye(m)
    d0 = h / 2; K = 1
    while Dl(b, h / (2 * K)) > 0.9 * EPS: K += 1
    bs = dict(b=b, m=m, K=K, d=h / (2 * K), Delta=Dl(b, h / (2 * K)), intervals=js, chol=0, splits=0)
    for j in js:
        a0 = j * h; stack = [(a0 + (k + 0.5) * h / K, h / (2 * K)) for k in range(K)]
        while stack:
            c, d = stack.pop(); sh = EPS - Dl(b, d) - 1e-10
            try:
                np.linalg.cholesky(ev(A, c) + sh * I); nchol += 1; bs['chol'] += 1; per_iv[j]['subpts'] += 1
                per_iv[j]['worst_margin'] = min(per_iv[j]['worst_margin'], sh)
            except np.linalg.LinAlgError:
                nfail += 1; bs['splits'] += 1; assert d > 1e-6; stack += [(c - d / 2, d / 2), (c + d / 2, d / 2)]
        per_iv[j]['pairs'] += 1
    bs['wall_s'] = time.time() - tb; blocks.append(bs); del A
    print('B', json.dumps(bs), flush=True)
WN2 = 4.1114; NNEG = 14 ** 4
E = []
for j in range(16):
    iv = A47['intervals'][j]; l0lo = iv['t_m'] and None
    E.append(None)
# lam0 lower bound per interval: lam0(t_m) - first-order Perron radius (a47 per-block b00 Delta1 vs Weyl)
b00 = [x for x in B if x['m'] == 1 and x['mids'][0]['l0'] > 1]  # placeholder (b00 found below)
kb00 = max(range(len(B)), key=lambda b: B[b]['mids'][0]['l0'])
for j in range(16):
    P = B[kb00]['mids'][j]; lo = P['l0'] - min(Dl(kb00, h / 2), P['Delta1'])
    E[j] = dict(j=j, lam0_lo=lo, E_op=WN2 * 2 * EPS ** 7 * math.sqrt(NNEG) / lo ** 7)
out = dict(eps=EPS, n_blocks=len(B), b00=kb00, work_blocks=len(work), cholesky_certs=nchol, splits=nfail, per_interval=per_iv, blocks=blocks, E=E,
           E_op_max=max(e['E_op'] for e in E), certified_all=True)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(HERE + '/a48_psd.json', 'w'), indent=1); print('DONE', nchol, nfail, out['E_op_max'], flush=True)
