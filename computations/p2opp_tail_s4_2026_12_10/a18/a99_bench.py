"""A99 Goal 2b (a99_bench.py): benchmark of Z_(1,1)(x) = -T_(1,1)(x)^7 / l0(x)^7 (l0 = top eigenvalue of the b00 block at the same x; exact power 7, same as a97/a98 zall) at 10 Delta_2D grid points (x = 2 pi j/304).
Per point: Tof time, full eigh time (T_b Hermitian, m=1260), spectrum, adaptive rank r for tau=1e-9 (Frobenius: sqrt(sum_{j>r} (|w_j|/l0)^14) <= tau; operator: (|w_{r+1}|/l0)^7 <= tau), bytes per point of the rank-r factor (m x r complex128 + r reals), direct T7 time.  U(1)-false, float64."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a99_common import *
PL = [(152, 0), (39, 39), (76, 38), (95, 19), (0, 0), (114, 0), (114, 38), (60, 20), (130, 10), (20, 10)]; tau = 1e-9; N = 304
b11 = kid[(1, 1)]; BMa, QHa = stage(b00, '/tmp/ym35/a99'); BMb, QHb = stage(b11, '/tmp/ym35/a99'); log('staged'); rows = []
for (j, k) in PL:
    x = (2 * math.pi * j / N, 2 * math.pi * k / N); t = time.time(); Tb00 = Tof(BMa, QHa, x); l0 = float(sl.eigh(Tb00, eigvals_only=True, check_finite=False)[-1]); t_b00 = time.time() - t
    t = time.time(); T = Tof(BMb, QHb, x); t_T = time.time() - t
    t = time.time(); w, V = sl.eigh(T, check_finite=False); t_eig = time.time() - t
    t = time.time(); Zd = -T7(T) / l0 ** 7; t_T7 = time.time() - t
    a = np.abs(w) / l0; o = np.argsort(-a); a = a[o]; ev = a ** 14; tail = np.sqrt(np.cumsum(ev[::-1])[::-1])
    rF = int(next(r for r in range(len(a) + 1) if (tail[r] if r < len(a) else 0.0) <= tau)); rO = int(next(r for r in range(len(a) + 1) if (a[r] ** 7 if r < len(a) else 0.0) <= tau))
    Zs = -(V * (w / l0) ** 7) @ V.conj().T; chk = float(np.abs(Zs - Zd).max())
    Vr = V[:, o[:rF]]; Zr = (Vr * (-(w[o[:rF]] / l0) ** 7)) @ Vr.conj().T; trunc = float(np.linalg.norm(Zr - Zd))
    row = dict(j=j, k=k, l0=l0, rho_over_l0=float(a[0]), t_b00_s=t_b00, t_T_s=t_T, t_eigh_s=t_eig, t_T7_s=t_T7, rank_frob_1e9=rF, rank_op_1e9=rO, n_gt_0p1=int((a > 0.1).sum()), ZF=float(np.linalg.norm(Zd)), spec_vs_direct_maxabs=chk, trunc_F_actual=trunc, bytes_rank_r=int(1260 * rF * 16 + rF * 8))
    rows.append(row); log('PT', json.dumps(row))
BMa.close(); BMb.close(); tp = np.mean([r['t_b00_s'] + r['t_T_s'] + r['t_eigh_s'] for r in rows]); rF_ = [r['rank_frob_1e9'] for r in rows]; by = np.mean([r['bytes_rank_r'] for r in rows])
out = dict(rows=rows, mean_time_per_pt_s=float(tp), mean_rankF=float(np.mean(rF_)), max_rankF=max(rF_), mean_bytes=float(by), est_wall_5929_h=float(tp * 5929 / 3600), est_wall_11552_h=float(tp * 11552 / 3600), est_disk_5929_GB=float(by * 5929 / 1e9), est_disk_11552_GB=float(by * 11552 / 1e9), U1='U(1)-false', maxrss_MiB=rss(), wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a99_bench.json'), 'w'), indent=1); log('DONE', json.dumps({k: v for k, v in out.items() if k != 'rows'}))
