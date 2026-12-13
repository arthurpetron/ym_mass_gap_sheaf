"""A121 (a121_blocks.py): per-block exact Fourier pass over ALL 145 charge blocks of the ex model at psi-independent twist (C1 = [3pi/4, 3pi/4+pi/64] x [0, pi/64]).
T_b(z) = sum_k e^{ik.z} T_{b,k}, 85 frequencies (|k_j| <= 6, k0 = k1 mod 2), T_{b,k} = kh (M_k + M_{-k}^*)/2 kh, T_{b,-k} = T_{b,k}^* (A119/A120 structure, proved).
For each block (streamed, one at a time; Perron block (0,0) reuses the exact a120_tk 2-norms):
  nb_k = min(||T_k||_F, sqrt(||T_k||_1 ||T_k||_inf))  (rigorous* upper bound on ||T_k||_2; float64),
  S_j = sum_{all 85 k} |k_j| nb_k,  sum_k nb_k,  M-bounds  Mst_j(R) = sum_k e^{|k_j| R} nb_k >= sup ||T_b(z)|| and
  Dst_j(R) = sum_k |k_o| e^{|k_j| R} nb_k >= sup ||d_o T_b(z)|| on the R-stadium in z_j (other coordinate o real), R = pi/16;
  sign condition: 3x3 sub-cells of half-width h = pi/384; lam_min(T_b(t_c)) (eigvalsh of the exact Fourier sum at the 9 centres) minus the real
  drift h (S_0 + S_1) (|e^{ik.t} - e^{ik.t_c}| <= |k.(t - t_c)|) must exceed -(cut s0/2)^{1/7} = -0.161 (A118 validity).
  Recon check: Fourier sum at the C1 centre vs direct texb22 T_b(t*).  Coefficients stored raw in /tmp/ym35/a121/Tk (scratch, NOT committed).  U(1)-false."""
import numpy as np, os, json, math, time, resource, sys
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
src = open(os.path.join(HERE, 'texb22.py')).read().split("if __name__ == '__main__':")[0]
OUT = '/tmp/ym35/a121/Tk'; os.makedirs(OUT, exist_ok=True); os.environ['A18DATA'] = '/tmp/ym35/a121'
c0, c1 = 3 * math.pi / 4 + math.pi / 128, math.pi / 128; h = math.pi / 384; R = math.pi / 16; THR = -0.161
os.environ['TA'] = repr(c0 - math.pi / 2); os.environ['TB'] = repr(c1 - math.pi / 2)
g = dict(__name__='a121b', __file__=os.path.join(HERE, 'texb22.py')); exec(src, g)
d, D, T, w, Ym, fcoef = g['d'], g['D'], g['T'], g['w'], g['Ym'], g['fcoef']; BL = g['BL']
Pk = {}
for tt in range(T + 1):
    ct = fcoef(tt, w)
    for a in range(tt + 1):
        for b in range(tt + 1):
            A = Ym(tt, a, b); k = (2 * a - tt, 2 * b - tt); Pk[k] = Pk.get(k, 0) + ct * np.kron(A[:D, :d], A.T[:D, :d])
half = sorted(k for k in Pk if k > (-k[0], -k[1]) or k == (0, 0)); ops0 = g['OPS'][0]
P120 = json.load(open(os.path.join(HERE, 'a120_tk.json')))['normT_k']
cent = [(c0 + i * 2 * h, c1 + j * 2 * h) for i in (-1, 0, 1) for j in (-1, 0, 1)]
H2 = math.pi / 256; cent2 = [(c0 + i * H2, c1 + j * H2) for i in (-1, 1) for j in (-1, 1)] + [(c0, c1)]   # large blocks (m > 1000): 2x2 sub-cells + centre (1 GiB cap)
keys = sorted(BL.keys, key=lambda k: len(BL.BLK[k])); JL = '/tmp/ym35/a121/blocks.jsonl'
done = set()
if os.path.exists(JL):
    for l in open(JL): done.add(tuple(json.loads(l)['key']))
def nb(X): return min(float(np.linalg.norm(X)), math.sqrt(float(np.abs(X).sum(0).max()) * float(np.abs(X).sum(1).max())))
for key in keys:
    if key in done: continue
    tb = time.time(); I = BL.BLK[key]; m = len(I); kh = BL.kh[I]
    if key == (0, 0): continue   # Perron block: sign condition A119 (rigorous*, -0.073), norms a120_tk; added in the summary
    big = m > 1000; CC = cent2 if big else cent; hh = H2 if big else h
    g['OPS'][0] = ops0; Ic, Mc, _, _ = g['Mex_block'](key, 32); Tdir = kh[:, None] * (0.5 * (Mc + Mc.conj().T)) * kh[None, :]; del Mc
    acc = [np.zeros((m, m), complex) for _ in CC]; norms = {}
    for k in half:
        km = (-k[0], -k[1])
        if key == (0, 0):
            X = np.fromfile(f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin', dtype=np.complex128).reshape(m, m); norms[k] = P120[f'{k[0]},{k[1]}']
        else:
            g['OPS'][0] = (ops0[0], ops0[1], Pk[k], ops0[3]); A = g['Mex_block'](key, 32)[1]
            if km == k: B = A
            else: g['OPS'][0] = (ops0[0], ops0[1], Pk[km], ops0[3]); B = g['Mex_block'](key, 32)[1]
            X = kh[:, None] * (0.5 * (A + B.conj().T)) * kh[None, :]; del A, B
            np.ascontiguousarray(X).tofile(os.path.join(OUT, f'b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin')); norms[k] = nb(X)
        for a, (u, v) in zip(acc, CC):
            ph = np.exp(1j * (k[0] * u + k[1] * v)); a += ph * X
            if km != k: a += np.conj(ph) * X.conj().T
        del X
    g['OPS'][0] = ops0
    allk = [(k, v) for k, v in norms.items()] + [((-k[0], -k[1]), v) for k, v in norms.items() if k != (0, 0)]
    S0 = sum(abs(k[0]) * v for k, v in allk); S1 = sum(abs(k[1]) * v for k, v in allk); Sn = sum(v for k, v in allk)
    rec = float(np.linalg.norm(acc[-1] - Tdir) if big else np.linalg.norm(acc[4] - Tdir, 2))
    lmins = []; lmaxs = []
    for a in acc:
        ev = np.linalg.eigvalsh(0.5 * (a + a.conj().T)); lmins.append(float(ev[0])); lmaxs.append(float(ev[-1]))
    del acc, Tdir
    drift = hh * (S0 + S1)
    r = dict(key=list(key), m=m, h=hh, n_subcells=4 if big else 9, sum_nb=Sn, S0=S0, S1=S1, drift=drift, lam_min_centres=min(lmins), lam_max_centres=max(lmaxs), lower=min(lmins) - drift, sign_ok=min(lmins) - drift > THR,
             recon_err=rec, Mst={str(j): sum(math.exp(abs(k[j]) * R) * v for k, v in allk) for j in (0, 1)}, Dst={str(j): sum(abs(k[1 - j]) * math.exp(abs(k[j]) * R) * v for k, v in allk) for j in (0, 1)},
             wall=time.time() - tb, rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
    open(JL, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), round(time.time() - t00), flush=True)
rs = [json.loads(l) for l in open(JL)]
nk = {tuple(int(x) for x in k.split(',')): v for k, v in P120.items()}; allk = list(nk.items()) + [((-k[0], -k[1]), v) for k, v in nk.items() if k != (0, 0)]
S0p = sum(abs(k[0]) * v for k, v in allk); S1p = sum(abs(k[1]) * v for k, v in allk); a119 = json.load(open(os.path.join(HERE, 'a119_sub.json')))
rs.append(dict(key=[0, 0], m=1468, sum_nb=sum(v for k, v in allk), S0=S0p, S1=S1p, h=a119['subcell_halfwidth'], drift=a119['drift_bound'], lam_min_centres=min(p['lam_min'] for p in a119['points']),
               lam_max_centres=max(p['lam0'] for p in a119['points']), lower=a119['min_lower'], sign_ok=a119['sign_condition_perron_block'], recon_err=json.load(open(os.path.join(HERE, 'a120_tk.json')))['recon_err_2norm'],
               Mst={str(j): sum(math.exp(abs(k[j]) * R) * v for k, v in allk) for j in (0, 1)}, Dst={str(j): sum(abs(k[1 - j]) * math.exp(abs(k[j]) * R) * v for k, v in allk) for j in (0, 1)}, source='A119 a119_sub (sign) + A120 a120_tk (exact 2-norms)'))
out = dict(n_blocks=len(rs), all_sign_ok=all(x['sign_ok'] for x in rs), min_lower=min(x['lower'] for x in rs), worst_block=min(rs, key=lambda x: x['lower'])['key'],
           max_drift=max(x['drift'] for x in rs), max_recon_err=max(x['recon_err'] for x in rs), max_Mst=max(max(x['Mst'].values()) for x in rs), max_Dst=max(max(x['Dst'].values()) for x in rs),
           max_lam_max=max(x['lam_max_centres'] for x in rs), h=h, R=R, threshold=THR, blocks=rs)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a121_blocks.json'), 'w'), indent=0); print(json.dumps({k: v for k, v in out.items() if k != 'blocks'}), 'DONE', flush=True)
