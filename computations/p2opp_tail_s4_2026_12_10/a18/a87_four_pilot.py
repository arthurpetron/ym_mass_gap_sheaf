"""A87 Goal 1b (a87_four_pilot.py): checkpointed real-axis b00 Fourier sample runner (N = 304 grid on T^2, points in Delta_2D = {0 <= t1 <= t0, t0 + t1 <= pi}).
Per point: T(x) = B0 + U + U^dagger (grouped zgemm, a87_b00_bench staging), TOP-r eigenpairs only (LAPACK zheevr, subset_by_index), stored as low-rank factor (w_r, V_r) of
  Z00(x) = c v0 v0^dagger - sum_{kept j>=1} (w_j/w_0)^7 v_j v_j^dagger.
TRUNCATION LEMMA (proved): dropped eigenvalues satisfy sum_drop w_j^2 = ||T||_F^2 - sum_kept w_j^2 =: D2, each |w_j| <= sqrt(D2), so the dropped Frobenius mass
  ||Z - Z_r||_F^2 = sum_drop (w_j/w_0)^14 <= (D2 / w_0^2)^7.   (float: D2 += 4 m eps ||T||_F^2; rigorous* (float)).
Checkpoint: one JSON line per point in /tmp/ym35/a87/four/ckpt.jsonl, factors in /tmp/ym35/a87/four/p_j_k.npy (scratch, never committed).  Env NPTS (pilot size), RANK.
Drift check: 3 pilot points re-evaluated by the full-eigh dense evaluator (a87_b00_bench fast_Z) and compared with the low-rank reconstruction.  U(1)-false; timings numeric."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
C0c = 0.715; pi = math.pi; t00 = time.time(); OUT = '/tmp/ym35/a87/four'; os.makedirs(OUT, exist_ok=True); EPS = 2.220446049250313e-16
N = 304; NPTS = int(os.environ.get('NPTS', '96')); RANK = int(os.environ.get('RANK', '128')); G = 8
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]; M2 = m * m; HL = harm_list(b00)
QL = [tuple(q) for q, r, gi in HL]; QH = sorted(set(q for q in QL if q[0] > 0 or (q[0] == 0 and q[1] > 0))); NS = len(QH) + 1
BF = open('/tmp/ym35/a87/B00.tmp', 'rb'); assert os.path.getsize('/tmp/ym35/a87/B00.tmp') == NS * M2 * 16
BF.seek(0); B0 = np.frombuffer(BF.read(M2 * 16), complex).reshape(m, m).copy(); CC = 1 << 15
def build_group(xs):
    E = np.array([[np.exp(1j * (q[0] * x[0] + q[1] * x[1])) for q in QH] for x in xs]); U = np.empty((len(xs), M2), complex); S = np.empty((NS - 1, CC), complex)
    for c0 in range(0, M2, CC):
        c1 = min(M2, c0 + CC); w = c1 - c0
        for i in range(NS - 1): BF.seek(((i + 1) * M2 + c0) * 16); S[i, :w] = np.frombuffer(BF.read(w * 16), complex)
        U[:, c0:c1] = E @ S[:, :w]
    for g in range(len(xs)):
        Ug = U[g].reshape(m, m); T = B0 + Ug + Ug.conj().T; yield 0.5 * (T + T.conj().T)
# grid points of T^2 at spacing 2 pi / N lying in Delta_2D (exact integer test: 0 <= k <= j, j + k <= N/2)
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]
ck = OUT + '/ckpt.jsonl'; done = set()
if os.path.exists(ck):
    for ln in open(ck): done.add(tuple(json.loads(ln)['jk']))
todo = [p for p in ALL if p not in done][:max(0, NPTS - len(done))]
log('grid points in Delta_2D', len(ALL), 'done', len(done), 'todo now', len(todo), 'rank', RANK)
fck = open(ck, 'a'); tts = []
for g0 in range(0, len(todo), G):
    grp = todo[g0:g0 + G]; tb = time.time(); xs = [(2 * pi * j / N, 2 * pi * k / N) for j, k in grp]; Ts = list(build_group(xs)); tbuild = (time.time() - tb) / len(grp)
    for (j, k), T in zip(grp, Ts):
        t = time.time(); TF2 = float(np.vdot(T, T).real)
        w, V = sl.eigh(T, subset_by_index=[m - RANK, m - 1], driver='evr', check_finite=False); l0 = float(w[-1])
        D2 = max(TF2 - float(np.sum(w * w)), 0.0) + 4 * m * EPS * TF2; tail = (D2 / l0 ** 2) ** 3.5
        np.save(f'{OUT}/p_{j}_{k}.npy', np.concatenate([w[None, :].astype(complex), V], axis=0)); te = time.time() - t
        rec = dict(jk=[j, k], x=[2 * pi * j / N, 2 * pi * k / N], l0=l0, w_lowest_kept_over_l0=float(w[0] / l0), tailF_bound=tail, sec_build=tbuild, sec_eig=te, rss=rss())
        fck.write(json.dumps(rec) + '\n'); fck.flush(); tts.append(tbuild + te)
    del Ts
    log('GROUP', g0 // G, grp[0], grp[-1], 's/pt', round(float(np.mean(tts[-len(grp):])), 3))
# drift check on 3 points: dense full-eigh Z vs low-rank reconstruction
recs = [json.loads(l) for l in open(ck)]; chk = []
for rec in [recs[0], recs[len(recs) // 2], recs[-1]]:
    j, k = rec['jk']; T = next(build_group([tuple(rec['x'])])); wf, Vf = sl.eigh(T, check_finite=False); s = (wf[:-1] / wf[-1]) ** 7
    Zd = -(Vf[:, :-1] * s) @ Vf[:, :-1].conj().T + C0c * np.outer(Vf[:, -1], Vf[:, -1].conj()); del Vf
    F = np.load(f'{OUT}/p_{j}_{k}.npy'); w = F[0].real; V = F[1:]; sr = (w[:-1] / w[-1]) ** 7
    Zr = -(V[:, :-1] * sr) @ V[:, :-1].conj().T + C0c * np.outer(V[:, -1], V[:, -1].conj())
    chk.append(dict(jk=[j, k], dense_vs_lowrank_F=float(np.linalg.norm(Zd - Zr)), ZF=float(np.linalg.norm(Zd)), tail_bound=rec['tailF_bound'], l0_diff=float(abs(wf[-1] - w[-1])))); del Zd, Zr, F
    log('DRIFT', json.dumps(chk[-1]))
import resource
st = dict(n_points_Delta=len(ALL), done=len(recs), mean_s_per_pt=float(np.mean([r['sec_build'] + r['sec_eig'] for r in recs])), max_tailF_bound=max(r['tailF_bound'] for r in recs),
          max_lowest_kept_ratio=max(r['w_lowest_kept_over_l0'] for r in recs), min_l0=min(r['l0'] for r in recs), rank=RANK, bytes_per_pt=(RANK + 1) * RANK * 16)
st['hours_all'] = st['mean_s_per_pt'] * len(ALL) / 3600; st['storage_GB_all'] = st['bytes_per_pt'] * len(ALL) / 1e9
out = dict(label='runner timings numeric; truncation lemma proved, bounds rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', N=N, summary=st, drift=chk,
           maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a87_four_pilot.json'), 'w'), indent=1); log('PILOT', json.dumps(st))
