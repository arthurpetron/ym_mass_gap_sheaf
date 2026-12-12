"""A93 (a93_audit.py): complete 5929/5929 integrity audit of the N = 304 real-axis b00 Fourier factor store /tmp/ym35/a87/four.  U(1)-false; float64 rigorous* (float); ||W||^2=4.1114 (A64).
Checks: (1) ckpt.jsonl has exactly the 5929 expected grid points (j,k), 0<=k<=j, j+k<=152, no duplicates (or consistent duplicates); (2) every p_j_k.npy exists, loads, shape (m+1, rank) complex, finite, w real ascending with w[-1] = l0 > 0 and ||v_j|| = 1, rank equals ckpt rank;
(3) global rank min/max/mean, global max tailF_bound, Cholesky flag on all records that carry one (lemma S), K=128 fallbacks, file counts, disk."""
import os, sys, json, glob, math, time
import numpy as np
OUT = '/tmp/ym35/a87/four'; N = 304; t0 = time.time()
ALL = [(j, k) for j in range(N // 2 + 1) for k in range(j + 1) if j + k <= N // 2]; exp = set(ALL)
recs = {}; dup = 0; dup_incons = 0; lines = 0
for ln in open(OUT + '/ckpt.jsonl'):
    r = json.loads(ln); lines += 1; jk = tuple(r['jk'])
    if jk in recs:
        dup += 1
        if recs[jk]['rank'] != r['rank']: dup_incons += 1
    recs[jk] = r
missing_rec = sorted(exp - set(recs)); extra_rec = sorted(set(recs) - exp)
files = set()
for f in os.listdir(OUT):
    if f.startswith('p_') and f.endswith('.npy'):
        a, b = f[2:-4].split('_'); files.add((int(a), int(b)))
missing_file = sorted(exp - files); extra_file = sorted(files - exp)
bad = []; ranks = []; maxres = 0.0; maxorth = 0.0; tot = 0; ok_load = 0; m = None; shapes = set()
for jk in ALL:
    if jk not in files: continue
    try:
        F = np.load(f'{OUT}/p_{jk[0]}_{jk[1]}.npy'); tot += F.nbytes
        r = F.shape[1]; w = F[0].real; V = F[1:]; m = F.shape[0] - 1; shapes.add(F.shape[0])
        if F.dtype != np.complex128 or not np.isfinite(F).all() or np.max(np.abs(F[0].imag)) > 0 or np.any(np.diff(w) < 0) or w[-1] <= 0 or jk not in recs or recs[jk]['rank'] != r: bad.append(jk); continue
        nrm = np.linalg.norm(V, axis=0); maxorth = max(maxorth, float(np.max(np.abs(nrm - 1)))); ranks.append(r); ok_load += 1
        if abs(w[-1] - recs[jk]['l0']) > 1e-12 * w[-1]: bad.append(jk)
    except Exception as e: bad.append((jk, repr(e)))
rk = np.array(ranks); R = [recs[jk] for jk in ALL if jk in recs]
tb = [r['tailF_bound'] for r in R]; withchol = [r for r in R if 'chol' in r]
du = sum(os.path.getsize(f) for f in glob.glob(OUT + '/p_*.npy'))
out = dict(label='integrity audit; rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', N=N, expected_points=len(ALL), ckpt_lines=lines, ckpt_unique=len(recs), dup_lines=dup, dup_inconsistent_rank=dup_incons,
    missing_ckpt=[list(x) for x in missing_rec], extra_ckpt=[list(x) for x in extra_rec], npy_files=len(files), missing_files=[list(x) for x in missing_file], extra_files=[list(x) for x in extra_file],
    loaded_clean=ok_load, corrupt_or_inconsistent=[str(x) for x in bad], m=m, row_counts=sorted(shapes), max_abs_colnorm_dev=maxorth,
    rank_min=int(rk.min()), rank_max=int(rk.max()), rank_mean=float(rk.mean()), rank_median=float(np.median(rk)), rank_hist={int(a): int((rk == a).sum()) for a in np.unique(rk)},
    max_tailF_bound_all=max(tb), n_tail_over_1e9=sum(1 for x in tb if x > 1e-9), n_with_chol_flag=len(withchol), n_chol_pass=sum(1 for r in withchol if r['chol']), n_chol_fail=sum(1 for r in withchol if not r['chol']),
    n_lemmaS=sum(1 for r in R if r.get('lemma') == 'S'), n_K128=sum(1 for r in R if r.get('K') == 128), n_rank128=int((rk == 128).sum()),
    disk_factors_GB=du / 1e9, loaded_bytes_GB=tot / 1e9, wall_s=time.time() - t0)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'a93_audit.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'rank_hist'}))
