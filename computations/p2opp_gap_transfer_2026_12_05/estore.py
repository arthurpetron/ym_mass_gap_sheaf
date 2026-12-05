"""Store B^_t and E = |B^_ex - g B^_t| charge blocks (g = (lam0_ex/lam0_t)^7 by default) to ebt_g.bin (raw complex128; NOT committed).
E_b >= +-D^_b holds blockwise by construction (|A| -+ A = 2 A_-+ >= 0, exact up to float eigh error, which we record).  Usage: estore.py [g]"""
import numpy as np, sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from tblocks import *
get = load(4); off = np.load(os.path.join(HERE, 'texb_SP4_off.npy')); tot = int(off[-1])
lam_t = lam_e = 0; g = None; recon = 0
if len(sys.argv) > 1: g = float(sys.argv[1])
else:
    for b in range(len(KEYS)):
        if KEYS[b] == (0, 0): lam_t = np.linalg.eigvalsh(get(0, b))[-1]; lam_e = np.linalg.eigvalsh(get(1, b))[-1]
    g = float((lam_e / lam_t) ** 7)
fh = open(os.path.join(HERE, 'ebt.bin'), 'wb'); fh.truncate(2 * tot * 16); s0 = 0; tmin = 9; normD = 0
for b, k in enumerate(KEYS):
    I = BL.BLK[k]; kh = BL.kh[I]; Bt, lt = Bhat(get(0, b), kh); Be, le = Bhat(get(1, b), kh)
    s0 = max(s0, lt.max() ** 7); tmin = min(tmin, lt.min()); Dh = Be - g * Bt; Dh = 0.5 * (Dh + Dh.conj().T)
    ev, Q = np.linalg.eigh(Dh); E = (Q * np.abs(ev)) @ Q.conj().T; normD = max(normD, np.abs(ev).max())
    recon = max(recon, float(np.abs((Q * ev) @ Q.conj().T - Dh).max()))
    for row, A in ((0, Bt), (1, E)): fh.seek((row * tot + int(off[b])) * 16); fh.write(np.ascontiguousarray(A).tobytes())
fh.close()
out = dict(gamma=g, s0=float(s0), Tt_min_eig=float(tmin), neg_mode_bound=float(abs(min(tmin, 0)) ** 7), max_norm_Dhat=float(normD), eigh_recon_err=recon,
           cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
print(json.dumps(out, indent=1)); json.dump(out, open(os.path.join(HERE, 'estore.json'), 'w'), indent=1)
