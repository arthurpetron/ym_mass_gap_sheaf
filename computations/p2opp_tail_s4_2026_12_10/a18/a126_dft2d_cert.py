"""A126 (a126_dft2d_cert.py): 2D torus-DFT Taylor coefficients of H(z) = E^T G'_poly(z) E on the A125 grid (rho, R, N) = (pi/24, pi/128, 18) around the C1 centre
t* = (3pi/4 + pi/128, pi/128), psi = pi/2, their Cholesky-certified block norms (A115 lemma, a116_lib.cert), and the A110 chord-lemma closure of C1.
Inputs (read-only): /tmp/ym35/a125/nodes/H{p}{r,i}.bin + nodes.jsonl (written by a125_dft2d.py; canonical points p <= conj(p), p = m0*N + m1, z_j = t_j* + R e^{2 pi i m_j/N});
non-canonical points from conjugate symmetry H(conj z) = conj(H(z)) (elementwise; same rule as a122 dft).
Stages (all resumable, strictly serial, run under run18.sh):
  coef   : streaming row-slab FFT2 over the 324 torus points -> real coefficient files /tmp/ym35/a125/coef/C{n0}_{n1}.bin (chat/N^2 real part, n x n float64, ~60 MB each;
           ~19.5 GB total), progress in coef/progress.json, per-coefficient max|Im| (should be roundoff: Taylor coefficients at a real centre are real) in coef/imag.json.
  cert   : per coefficient (n0, n1) with n0 >= 2 or n1 >= 2: PP/PQ/QQ op-norm upper bounds of chat (Frobenius if its weighted contribution is negligible, else Cholesky-certified mu),
           a = chat / R^{n0+n1}; appended to coef/cert.jsonl (resume skips done).
  final  : E_j = sum_{n_j >= 2, n_o >= 0} n_j(n_j-1) a_B delta^{n_j-2+n_o} + err (A125 aliasing+truncation bound, per direction), e_B = s^2/8 (E_0 + E_1), A110 Schur surplus with the
           A118-shifted (m, Lambda) = A116 C1 values - 1.27e-9.  Writes a127_dft2d_cert.json (name given on the command line).
Usage: a126_dft2d_cert.py coef | cert | final OUT.json.   rigorous* (float64) (Cholesky lemma + float64 FFT; FFT roundoff ~1e-16 relative not separately bounded).  U(1)-false."""
import numpy as np, sys, os, json, math, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
PI = math.pi; NN = 18; R = PI / 128; rho = PI / 24; delta = PI / 128; s = PI / 64; n = 2744
ND = '/tmp/ym35/a125/nodes'; CD = '/tmp/ym35/a125/coef'; os.makedirs(CD, exist_ok=True); t00 = time.time()
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
def cj(p): m0, m1 = divmod(p, NN); return ((-m0) % NN) * NN + (-m1) % NN
CAN = [p for p in range(NN * NN) if p <= cj(p)]; assert len(CAN) == NN * NN // 2 + 2
stage = sys.argv[1]
if stage == 'coef':
    done = {}
    for l in open(f'{ND}/nodes.jsonl'):
        j = json.loads(l)
        if j.get('N') == NN and abs(j['R'] - R) < 1e-15: done[j['p']] = j
    miss = [p for p in CAN if p not in done]
    if miss: sys.exit(f'missing {len(miss)} canonical nodes, e.g. {miss[:8]}')
    import scipy.fft as sf
    KS = 12; pf = f'{CD}/progress.json'; prog = json.load(open(pf)) if os.path.exists(pf) else dict(next_row=0, imag={}, absmax={})
    if prog['next_row'] == 0:
        for n0 in range(NN):
            for n1 in range(NN):
                with open(f'{CD}/C{n0}_{n1}.bin', 'wb') as f: f.truncate(n * n * 8)
    for r0 in range(prog['next_row'], n, KS):
        r1 = min(n, r0 + KS); k = r1 - r0; X = np.empty((NN, NN, k, n), complex)
        for p in CAN:
            Hr = np.fromfile(f'{ND}/H{p}r.bin', count=k * n, offset=r0 * n * 8).reshape(k, n); Hi = np.fromfile(f'{ND}/H{p}i.bin', count=k * n, offset=r0 * n * 8).reshape(k, n)
            m0, m1 = divmod(p, NN); X[m0, m1].real = Hr; X[m0, m1].imag = Hi
            q = cj(p)
            if q != p: q0, q1 = divmod(q, NN); X[q0, q1].real = Hr; X[q0, q1].imag = -Hi
            del Hr, Hi
        X = sf.fft2(X, axes=(0, 1), overwrite_x=True, workers=1); X /= NN * NN
        for n0 in range(NN):
            for n1 in range(NN):
                key = f'{n0}_{n1}'; Y = X[n0, n1]
                prog['imag'][key] = max(prog['imag'].get(key, 0.0), float(np.abs(Y.imag).max())); prog['absmax'][key] = max(prog['absmax'].get(key, 0.0), float(np.abs(Y.real).max()))
                with open(f'{CD}/C{key}.bin', 'r+b') as f: f.seek(r0 * n * 8); f.write(np.ascontiguousarray(Y.real).tobytes())
        del X; gc.collect(); prog['next_row'] = r1; json.dump(prog, open(pf + '.tmp', 'w')); os.replace(pf + '.tmp', pf)
        if (r0 // KS) % 20 == 0: log('slab', r0, r1)
    log('coef done')
elif stage == 'cert':
    from a116_lib import cert, CST
    prog = json.load(open(f'{CD}/progress.json')); assert prog['next_row'] >= n, 'coef stage incomplete'
    r = json.load(open('/tmp/ym35/a122/E.json'))['rank']; cf = f'{CD}/cert.jsonl'
    done = set(json.loads(l)['key'] for l in open(cf)) if os.path.exists(cf) else set()
    THR = 1e-11   # weighted-contribution threshold below which the Frobenius norm (always a valid op-norm bound) is used without Cholesky
    for n0 in range(NN):
        for n1 in range(NN):
            key = f'{n0}_{n1}'
            if (n0 < 2 and n1 < 2) or key in done: continue
            C = np.fromfile(f'{CD}/C{key}.bin').reshape(n, n); asym = float(np.abs(C - C.T).max()); C = 0.5 * (C + C.T)
            w = max(n0 * (n0 - 1) * delta ** max(n0 - 2, 0) * delta ** n1, n1 * (n1 - 1) * delta ** max(n1 - 2, 0) * delta ** n0) / R ** (n0 + n1)
            out = dict(key=key, n0=n0, n1=n1, asym=asym, weight=w, cR={}, how={})
            for nm, Y in (('PP', C[:r, :r]), ('PQ', C[:r, r:]), ('QQ', C[r:, r:])):
                fro = float(np.linalg.norm(Y))
                if fro * w < THR: out['cR'][nm] = fro; out['how'][nm] = 'frob'
                else: out['cR'][nm] = cert(np.ascontiguousarray(Y))[0]; out['how'][nm] = 'chol'
            out['a'] = {k_: v / R ** (n0 + n1) for k_, v in out['cR'].items()}; del C; gc.collect()
            open(cf, 'a').write(json.dumps(out) + '\n'); log('cert', json.dumps(out))
    log('cert done', json.dumps(CST))
elif stage == 'final':
    A = {}
    for l in open(f'{CD}/cert.jsonl'): j = json.loads(l); A[(j['n0'], j['n1'])] = j
    need = [(a, b) for a in range(NN) for b in range(NN) if not (a < 2 and b < 2)]; miss = [k for k in need if k not in A]; assert not miss, miss[:8]
    MJ = json.load(open(os.path.join(HERE, 'a125_M.json')))['rho24']; err = max(MJ['design']['R=0.02454,N=18']['err'], 7.2e-5)
    E = {}
    for j in (0, 1):
        E[j] = {B: err + sum((k[j] * (k[j] - 1)) * A[k]['a'][B] * delta ** (k[j] - 2 + k[1 - j]) for k in need if k[j] >= 2) for B in ('PP', 'PQ', 'QQ')}
    c1 = json.load(open(os.path.join(HERE, 'a116_c1.json')))['res']['True|0.95']; m0 = c1['m'] - 1.27e-9; L0 = c1['Lam'] - 1.27e-9
    e = {B: s * s / 8 * (E[0][B] + E[1][B]) for B in ('PP', 'PQ', 'QQ')}
    sur = m0 - e['PP'] - e['PQ'] ** 2 / (L0 - m0 - e['QQ']) if L0 - m0 - e['QQ'] > 0 else -1.0
    prog = json.load(open(f'{CD}/progress.json'))
    out = dict(N=NN, R=R, rho=rho, delta=delta, s=s, err_per_dir=err, E2D=E, e=e, m=m0, Lam=L0, surplus=sur, headroom=m0 / (m0 - sur) if sur > 0 else None,
               max_imag_coef=max(prog['imag'].values()), max_abs_coef=max(prog['absmax'].values()), n_chol=sum(v == 'chol' for j_ in A.values() for v in j_['how'].values()),
               n_frob=sum(v == 'frob' for j_ in A.values() for v in j_['how'].values()), maxrss_MiB=rss())
    json.dump(out, open(os.path.join(HERE, sys.argv[2]), 'w'), indent=1); log('FINAL', json.dumps(out))
