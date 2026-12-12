"""A93 (final resume; WALLCAP env; completes grid) (a93_four_run.py, = a91_four_run.py with output a93_four_run.json): SHARPER TRUNCATION LEMMA (proved) + resumed N = 304 real-axis b00 Fourier pass (/tmp/ym35/a87/four, same ckpt.jsonl, same p_j_k.npy format).
Evaluator identical to a87/a88 (Z00 = c v0 v0^dagger - sum_{j>=1} (w_j/w0)^7 v_j v_j^dagger, eigh 'evr' top-K).  U(1)-false.
LEMMA S (proved).  T Hermitian (m x m), eigenpairs (w_j, v_j), w_0 = lambda_max > 0.  Keep the top-r eigenpairs (algebraic order, the ones eigh returns).
Let a = max(w_r, tau) where w_r is the largest dropped eigenvalue (the (r+1)-th returned by eigh) and lambda_min(T) > -tau.  Then every dropped |w_j| <= a, and with
D2 = ||T||_F^2 - sum_{kept} w_j^2 >= sum_{dropped} w_j^2:
   || sum_{dropped} (w_j/w0)^7 v_j v_j^dagger ||_F = ( sum_{dropped} (w_j/w0)^14 )^{1/2} <= (a/w0)^6 ( sum_{dropped} (w_j/w0)^2 )^{1/2} <= (a/w0)^6 sqrt(D2)/w0.
(The A87/A88 lemma is the special case a = sqrt(D2).)  Proof: orthonormality of v_j gives the first equality; |w_j|^14 <= a^12 w_j^2 termwise.
Float realisation (rigorous* (float)): tau certified by fl-Cholesky of T + (tau - c) I (Rump-type criterion, c = 2 gamma_{m+2} tr(T + tau I), doubled for complex);
eigenvalue rounding delta = 10 m eps ||T||_F added to a and subtracted from w0; D2 inflated by 4 m eps ||T||_F^2 as in A88.
Rank: smallest r with bound <= TOL (1e-9 absolute).  First tries top-K1 (64) eigenpairs, falls back to top-128 if needed."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
C0c = 0.715; pi = math.pi; t00 = time.time(); OUT = '/tmp/ym35/a87/four'; EPS = 2.220446049250313e-16; N = 304; TOL = 1e-9; G = 8; K1 = int(os.environ.get('K1', '64')); K2 = 128
WALL = float(os.environ.get('WALLCAP', '900')); STG = '/tmp/ym35/a88/B00.tmp'
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b00]; M2 = m * m; HL = harm_list(b00)
QL = [tuple(q) for q, r, gi in HL]; QH = sorted(set(q for q in QL if q[0] > 0 or (q[0] == 0 and q[1] > 0))); slot = {(0, 0): 0}; slot.update({q: i + 1 for i, q in enumerate(QH)}); NS = len(QH) + 1
assert os.path.exists(STG) and os.path.getsize(STG) == NS * M2 * 16, 'staging missing'
BF = open(STG, 'rb'); B0 = np.frombuffer(BF.read(M2 * 16), complex).reshape(m, m).copy(); CC = 1 << 15
def build_group(xs):
    E = np.array([[np.exp(1j * (q[0] * x[0] + q[1] * x[1])) for q in QH] for x in xs]); U = np.empty((len(xs), M2), complex); S = np.empty((NS - 1, CC), complex)
    for c0 in range(0, M2, CC):
        c1 = min(M2, c0 + CC); w = c1 - c0
        for i in range(NS - 1): BF.seek(((i + 1) * M2 + c0) * 16); S[i, :w] = np.frombuffer(BF.read(w * 16), complex)
        U[:, c0:c1] = E @ S[:, :w]
    for g in range(len(xs)):
        Ug = U[g].reshape(m, m); T = B0 + Ug + Ug.conj().T; yield 0.5 * (T + T.conj().T)
def lmin_cert(T, tau):
    """fl-Cholesky certificate lambda_min(T) > -tau (rigorous* (float))."""
    g = (m + 2) * EPS / (1 - (m + 2) * EPS); A = T + tau * np.eye(m); trA = float(np.trace(A).real)
    if trA <= 0: return False
    c = 4 * g * trA
    try: sl.cholesky(A - c * np.eye(m), lower=True, check_finite=False); return True
    except sl.LinAlgError: return False
def tails_old(w, TF2, l0):
    cs = np.cumsum((w[::-1]) ** 2); D2 = np.maximum(TF2 - cs, 0.0) + 4 * m * EPS * TF2; return (D2 / l0 ** 2) ** 3.5
def tails_sharp(w, TF2, tau):
    """w ascending (top-K from eigh, w[-1] = w0).  out[r-1] = Lemma S bound keeping top r, r = 1..K-1 (r = K needs w_K: unknown -> inf)."""
    K = len(w); dl = 10 * m * EPS * math.sqrt(TF2); w0 = float(w[-1]) - dl; wd = w[::-1]  # descending
    cs = np.cumsum(wd ** 2); D2 = np.maximum(TF2 - cs, 0.0) + 4 * m * EPS * TF2
    out = np.full(K, np.inf)
    for r in range(1, K):
        a = max(float(wd[r]) + dl, tau); out[r - 1] = (a / w0) ** 6 * math.sqrt(D2[r - 1]) / w0
    return out
def point(T):
    TF2 = float(np.vdot(T, T).real); t = time.time()
    for K in (K1, K2):
        w, V = sl.eigh(T, subset_by_index=[m - K, m - 1], driver='evr', check_finite=False); l0 = float(w[-1])
        tau = 1e-3 * l0; okc = lmin_cert(T, tau)
        if not okc: tau = math.sqrt(TF2)   # fallback: no certificate -> trivial |w| <= ||T||_F
        tb = tails_sharp(w, TF2, tau)
        if np.any(tb <= TOL): r = int(np.argmax(tb <= TOL)) + 1; return dict(K=K, w=w, V=V, l0=l0, r=r, bound=float(tb[r - 1]), chol=okc, tau=tau, TF2=TF2, old=float(tails_old(w, TF2, l0)[-1]))
    to = tails_old(w, TF2, l0); return dict(K=K2, w=w, V=V, l0=l0, r=K2, bound=float(min(to[-1], tb[-2] if np.isfinite(tb[-2]) else to[-1])), chol=okc, tau=tau, TF2=TF2, old=float(to[-1]))
# ---- Lemma S at V(pi,0) and dm: full spectrum, exact dropped mass vs bound, minimal rank
safety = []
for nm, x in (('V_pi0', (pi, 0.0)), ('dm', (0.8053981633974483, 0.8053981633974483))):
    T = next(build_group([x])); TF2 = float(np.vdot(T, T).real); wf = sl.eigh(T, eigvals_only=True, check_finite=False); l0 = float(wf[-1])
    P = point(T); r = P['r']
    exact_r = float(np.sqrt(np.sum((wf[:-r] / l0) ** 14))); wt = wf[-K2:]; tb_full = tails_sharp(wt, TF2, 1e-3 * l0)
    r_exact_min = next(rr for rr in range(1, m) if np.sqrt(np.sum((wf[:-rr] / l0) ** 14)) <= TOL)
    safety.append(dict(point=nm, x=list(x), l0=l0, lam_min=float(wf[0]), lam_min_over_l0=float(wf[0] / l0), chol_cert_tau=P['tau'], chol_ok=P['chol'], r_sharp=r, K_used=P['K'], bound_sharp_r=P['bound'], exact_r=exact_r,
        r_exact_min=r_exact_min, old_bound_128=P['old'], sharp_bound_at={str(k): float(tb_full[k - 1]) for k in (16, 24, 32, 48, 64, 96, 127)}, MB_per_pt=(m + 1) * r * 16 / 1e6)); del T
    log('SAFETY', json.dumps(safety[-1]))
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]
ck = OUT + '/ckpt.jsonl'; done = set(tuple(json.loads(ln)['jk']) for ln in open(ck))
n0 = len(done); todo = [p for p in ALL if p not in done]; log('grid', len(ALL), 'done', n0, 'todo', len(todo))
fck = open(ck, 'a'); new = []; tb0 = time.time()
for g0 in range(0, len(todo), G):
    if time.time() - t00 > WALL: break
    grp = todo[g0:g0 + G]; tb = time.time(); xs = [(2 * pi * j / N, 2 * pi * k / N) for j, k in grp]; Ts = list(build_group(xs)); tbuild = (time.time() - tb) / len(grp)
    for (j, k), T in zip(grp, Ts):
        t = time.time(); P = point(T); r = P['r']; w = P['w']; V = P['V']
        np.save(f'{OUT}/p_{j}_{k}.npy', np.concatenate([w[None, -r:].astype(complex), V[:, -r:]], axis=0)); te = time.time() - t
        rec = dict(jk=[j, k], x=list(xs[grp.index((j, k))]), l0=P['l0'], rank=r, K=P['K'], lemma='S', chol=P['chol'], w_lowest_kept_over_l0=float(w[-r] / P['l0']), tailF_bound=P['bound'], tail_old_K=P['old'], sec_build=tbuild, sec_eig=te, rss=rss())
        fck.write(json.dumps(rec) + '\n'); fck.flush(); new.append(rec)
    del Ts
    if (g0 // G) % 10 == 0: log('GROUP', g0 // G, grp[-1], 'r', new[-1]['rank'], 's/pt', round(float(np.mean([r_['sec_build'] + r_['sec_eig'] for r_ in new[-len(grp):]])), 3))
chk = []
for rec in [new[0], new[len(new) // 2], new[-1]]:
    j, k = rec['jk']; T = next(build_group([tuple(rec['x'])])); wf, Vf = sl.eigh(T, check_finite=False); r = rec['rank']; s = (wf[:-1] / wf[-1]) ** 7
    Zd = -(Vf[:, :-1] * s) @ Vf[:, :-1].conj().T + C0c * np.outer(Vf[:, -1], Vf[:, -1].conj())
    sr_ = (wf[-r:-1] / wf[-1]) ** 7; Zdr = -(Vf[:, -r:-1] * sr_) @ Vf[:, -r:-1].conj().T + C0c * np.outer(Vf[:, -1], Vf[:, -1].conj()); del Vf
    F = np.load(f'{OUT}/p_{j}_{k}.npy'); w = F[0].real; V = F[1:]; sr = (w[:-1] / w[-1]) ** 7
    Zr = -(V[:, :-1] * sr) @ V[:, :-1].conj().T + C0c * np.outer(V[:, -1], V[:, -1].conj())
    chk.append(dict(jk=[j, k], rank=r, drift_same_rank_F=float(np.linalg.norm(Zdr - Zr)), dense_full_vs_lowrank_F=float(np.linalg.norm(Zd - Zr)), tail_bound=rec['tailF_bound'], l0_diff=float(abs(wf[-1] - w[-1])))); del Zd, Zr, Zdr, F
    log('DRIFT', json.dumps(chk[-1]))
recs = [json.loads(l) for l in open(ck)]; nd = len(recs)
import resource, glob
du = sum(os.path.getsize(f) for f in glob.glob(OUT + '/p_*.npy'))
sp = float(np.mean([r_['sec_build'] + r_['sec_eig'] for r_ in new])); mb_new = float(np.mean([(m + 1) * r_['rank'] * 16 for r_ in new])) / 1e6
out = dict(label='Lemma S proved; bounds rigorous* (float); timings numeric; U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', N=N, TOL=TOL, n_points_Delta=len(ALL),
    done_before=n0, done_now=nd, new_points=len(new), batch_wall_s=time.time() - tb0, mean_s_per_pt=sp, max_tailF_bound_new=max(r_['tailF_bound'] for r_ in new),
    chol_cert_all=all(r_['chol'] for r_ in new), K_fallback_128=sum(r_['K'] == K2 for r_ in new),
    rank_min=min(r_['rank'] for r_ in new), rank_max=max(r_['rank'] for r_ in new), rank_mean=float(np.mean([r_['rank'] for r_ in new])), mean_MB_per_pt_new=mb_new,
    disk_factors_GB=du / 1e9, staging_GB=os.path.getsize(STG) / 1e9, remaining_points=len(ALL) - nd, remaining_hours=(len(ALL) - nd) * sp / 3600, projected_disk_total_GB=du / 1e9 + (len(ALL) - nd) * mb_new / 1e3,
    projected_disk_if_all_rank128_GB=len(ALL) * (m + 1) * 128 * 16 / 1e9,
    rank_safety=safety, drift=chk, last_jk=new[-1]['jk'], maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a93_four_run.json'), 'w'), indent=1); log('FOUR', json.dumps({k: v for k, v in out.items() if k not in ('rank_safety', 'drift')}))
