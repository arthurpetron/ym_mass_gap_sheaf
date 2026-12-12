"""A88 Goal 2 (a88_four_run.py): resumable N = 304 real-axis b00 Fourier sample pass, ADAPTIVE-RANK low-rank factors (resumes /tmp/ym35/a87/four, same ckpt.jsonl).
Identical evaluator to a87_four_pilot.py (exact identity Z00 = c v0 v0^dagger - sum_{j>=1} (w_j/w0)^7 v_j v_j^dagger; top-128 eigh 'evr').  NEW: store only the smallest rank r(x) <= 128
whose TRUNCATION LEMMA bound (proved, A87) ((||T||_F^2 - sum_{top r} w^2 + 4 m eps ||T||_F^2) / w0^2)^{7/2} <= TOL (1e-9 absolute, ||Z00||_F ~ 0.715).  The bound is rigorous whatever
the dropped spectrum (all dropped mass enters D2), rigorous* (float).  Storage decision: streaming in-band DFT coefficients would need (2K+1)^2 dense 1468^2 matrices (34.5 MB each;
K = 10 -> 15 GB) because each coefficient needs ALL grid points first, so adaptive low-rank factor storage is the smaller exact representation.
Safety check of rank 128 at V(pi,0) and dm: full eigh, exact dropped Frobenius mass vs the lemma bound.  Drift check: 3 batch points dense vs low-rank.  U(1)-false; timings numeric."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
C0c = 0.715; pi = math.pi; t00 = time.time(); OUT = '/tmp/ym35/a87/four'; EPS = 2.220446049250313e-16; N = 304; RANK = 128; TOL = 1e-9; G = 8
WALL = float(os.environ.get('WALLCAP', '480')); STG = '/tmp/ym35/a88/B00.tmp'
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]; M2 = m * m; HL = harm_list(b00)
QL = [tuple(q) for q, r, gi in HL]; QH = sorted(set(q for q in QL if q[0] > 0 or (q[0] == 0 and q[1] > 0))); slot = {(0, 0): 0}; slot.update({q: i + 1 for i, q in enumerate(QH)}); NS = len(QH) + 1
if not (os.path.exists(STG) and os.path.getsize(STG) == NS * M2 * 16):
    BF = open(STG, 'w+b'); BF.truncate(NS * M2 * 16); done_s = set()
    for q, r, gi in HL:
        q = tuple(q)
        if q in slot:
            A = image(gi, r, b00); s = slot[q]
            if s in done_s: BF.seek(s * M2 * 16); A = A + np.frombuffer(BF.read(M2 * 16), complex).reshape(m, m)
            BF.seek(s * M2 * 16); BF.write(np.ascontiguousarray(A).tobytes()); done_s.add(s); del A
    BF.close(); log('STAGED', NS)
BF = open(STG, 'rb'); B0 = np.frombuffer(BF.read(M2 * 16), complex).reshape(m, m).copy(); CC = 1 << 15
def build_group(xs):
    E = np.array([[np.exp(1j * (q[0] * x[0] + q[1] * x[1])) for q in QH] for x in xs]); U = np.empty((len(xs), M2), complex); S = np.empty((NS - 1, CC), complex)
    for c0 in range(0, M2, CC):
        c1 = min(M2, c0 + CC); w = c1 - c0
        for i in range(NS - 1): BF.seek(((i + 1) * M2 + c0) * 16); S[i, :w] = np.frombuffer(BF.read(w * 16), complex)
        U[:, c0:c1] = E @ S[:, :w]
    for g in range(len(xs)):
        Ug = U[g].reshape(m, m); T = B0 + Ug + Ug.conj().T; yield 0.5 * (T + T.conj().T)
def tails(w, TF2, l0):
    cs = np.cumsum((w[::-1]) ** 2); D2 = np.maximum(TF2 - cs, 0.0) + 4 * m * EPS * TF2; return (D2 / l0 ** 2) ** 3.5   # tails[r-1] = bound keeping top r
# ---- rank safety at V(pi,0), dm (full spectrum)
safety = []
for nm, x in (('V_pi0', (pi, 0.0)), ('dm', (0.8053981633974483, 0.8053981633974483))):
    T = next(build_group([x])); TF2 = float(np.vdot(T, T).real); wf = sl.eigh(T, eigvals_only=True, check_finite=False); l0 = float(wf[-1])
    wt = wf[-RANK:]; tb = tails(wt, TF2, l0); r = int(np.argmax(tb <= TOL)) + 1 if np.any(tb <= TOL) else RANK
    exact128 = float(np.sqrt(np.sum((wf[:-RANK] / l0) ** 14))); exactr = float(np.sqrt(np.sum((wf[:-r] / l0) ** 14)))
    safety.append(dict(point=nm, x=list(x), l0=l0, min_eig_over_l0=float(wf[0] / l0), bound128=float(tb[-1]), exact128=exact128, r_adapt=r, bound_r=float(tb[r - 1]), exact_r=exactr)); del T
    log('SAFETY', json.dumps(safety[-1]))
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]
ck = OUT + '/ckpt.jsonl'; done = set(tuple(json.loads(ln)['jk']) for ln in open(ck))
n0 = len(done); todo = [p for p in ALL if p not in done]; log('grid', len(ALL), 'done', n0, 'todo', len(todo))
fck = open(ck, 'a'); new = []; tb0 = time.time()
for g0 in range(0, len(todo), G):
    if time.time() - t00 > WALL: break
    grp = todo[g0:g0 + G]; tb = time.time(); xs = [(2 * pi * j / N, 2 * pi * k / N) for j, k in grp]; Ts = list(build_group(xs)); tbuild = (time.time() - tb) / len(grp)
    for (j, k), T in zip(grp, Ts):
        t = time.time(); TF2 = float(np.vdot(T, T).real)
        w, V = sl.eigh(T, subset_by_index=[m - RANK, m - 1], driver='evr', check_finite=False); l0 = float(w[-1]); tb_ = tails(w, TF2, l0)
        r = int(np.argmax(tb_ <= TOL)) + 1 if np.any(tb_ <= TOL) else RANK
        np.save(f'{OUT}/p_{j}_{k}.npy', np.concatenate([w[None, -r:].astype(complex), V[:, -r:]], axis=0)); te = time.time() - t
        rec = dict(jk=[j, k], x=list(xs[grp.index((j, k))]), l0=l0, rank=r, w_lowest_kept_over_l0=float(w[-r] / l0), tailF_bound=float(tb_[r - 1]), tail128=float(tb_[-1]), sec_build=tbuild, sec_eig=te, rss=rss())
        fck.write(json.dumps(rec) + '\n'); fck.flush(); new.append(rec)
    del Ts
    if (g0 // G) % 10 == 0: log('GROUP', g0 // G, grp[-1], 'r', new[-1]['rank'], 's/pt', round(float(np.mean([r_['sec_build'] + r_['sec_eig'] for r_ in new[-len(grp):]])), 3))
chk = []
for rec in [new[0], new[len(new) // 2], new[-1]]:
    j, k = rec['jk']; T = next(build_group([tuple(rec['x'])])); wf, Vf = sl.eigh(T, check_finite=False); s = (wf[:-1] / wf[-1]) ** 7
    Zd = -(Vf[:, :-1] * s) @ Vf[:, :-1].conj().T + C0c * np.outer(Vf[:, -1], Vf[:, -1].conj()); del Vf
    F = np.load(f'{OUT}/p_{j}_{k}.npy'); w = F[0].real; V = F[1:]; sr = (w[:-1] / w[-1]) ** 7
    Zr = -(V[:, :-1] * sr) @ V[:, :-1].conj().T + C0c * np.outer(V[:, -1], V[:, -1].conj())
    chk.append(dict(jk=[j, k], rank=rec['rank'], dense_vs_lowrank_F=float(np.linalg.norm(Zd - Zr)), tail_bound=rec['tailF_bound'], l0_diff=float(abs(wf[-1] - w[-1])))); del Zd, Zr, F
    log('DRIFT', json.dumps(chk[-1]))
recs = [json.loads(l) for l in open(ck)]; nd = len(recs)
import resource, glob
du = sum(os.path.getsize(f) for f in glob.glob(OUT + '/p_*.npy'))
sp = float(np.mean([r_['sec_build'] + r_['sec_eig'] for r_ in new])); mb_new = float(np.mean([(r_['rank'] + 1) * r_['rank'] * 0 + (m + 1) * r_['rank'] * 16 for r_ in new])) / 1e6
out = dict(label='truncation lemma proved, bounds rigorous* (float); timings numeric; U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', N=N, TOL=TOL, n_points_Delta=len(ALL),
    done_before=n0, done_now=nd, new_points=len(new), batch_wall_s=time.time() - tb0, mean_s_per_pt=sp, max_tailF_bound_new=max(r_['tailF_bound'] for r_ in new), max_tail128_new=max(r_['tail128'] for r_ in new),
    rank_min=min(r_['rank'] for r_ in new), rank_max=max(r_['rank'] for r_ in new), rank_mean=float(np.mean([r_['rank'] for r_ in new])), mean_MB_per_pt_new=mb_new,
    disk_factors_GB=du / 1e9, staging_GB=os.path.getsize(STG) / 1e9, remaining_points=len(ALL) - nd, remaining_hours=(len(ALL) - nd) * sp / 3600, projected_disk_total_GB=du / 1e9 + (len(ALL) - nd) * mb_new / 1e3,
    rank_safety=safety, drift=chk, last_jk=new[-1]['jk'], maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a88_four_run.json'), 'w'), indent=1); log('FOUR', json.dumps({k: v for k, v in out.items() if k not in ('rank_safety', 'drift')}))
