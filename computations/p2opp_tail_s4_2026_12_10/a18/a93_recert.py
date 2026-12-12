"""A93 (a93_recert.py): re-certify the 416 LEGACY points (96 A87-pilot + 320 A88; fixed rank-128 factors, OLD lemma, max tail bound 2.79e-9 > TOL = 1e-9) with the A89+ Lemma S adaptive-rank evaluator (exec of a93_four_run.py's header: same build_group/point/lmin_cert/tails_sharp).
Writes new factors to /tmp/ym35/a93/recert/ and records to recert/ckpt_recert.jsonl; the swap into /tmp/ym35/a87/four is a separate step after verification.  U(1)-false; rigorous* (float); ||W||^2 = 4.1114 (A64)."""
import os, sys, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
src = open(os.path.join(HERE, 'a93_four_run.py')).read().split('# ---- Lemma S at')[0]
exec(compile(src, 'a93_four_hdr', 'exec'))
RD = '/tmp/ym35/a93/recert'; os.makedirs(RD, exist_ok=True)
leg = [tuple(json.loads(l)['jk']) for l in open(OUT + '/ckpt.jsonl') if 'lemma' not in json.loads(l)]
fr = RD + '/ckpt_recert.jsonl'; have = set(tuple(json.loads(l)['jk']) for l in open(fr)) if os.path.exists(fr) else set()
todo = [p for p in leg if p not in have]; log('legacy', len(leg), 'todo', len(todo)); fo = open(fr, 'a'); new = []
for g0 in range(0, len(todo), G):
    grp = todo[g0:g0 + G]; tb = time.time(); xs = [(2 * pi * j / N, 2 * pi * k / N) for j, k in grp]; Ts = list(build_group(xs)); tbuild = (time.time() - tb) / len(grp)
    for (j, k), T, x in zip(grp, Ts, xs):
        t = time.time(); P = point(T); r = P['r']; w = P['w']; V = P['V']
        np.save(f'{RD}/p_{j}_{k}.npy', np.concatenate([w[None, -r:].astype(complex), V[:, -r:]], axis=0))
        rec = dict(jk=[j, k], x=list(x), l0=P['l0'], rank=r, K=P['K'], lemma='S', chol=P['chol'], w_lowest_kept_over_l0=float(w[-r] / P['l0']), tailF_bound=P['bound'], tail_old_K=P['old'], sec_build=tbuild, sec_eig=time.time() - t, rss=rss(), recert=True)
        fo.write(json.dumps(rec) + '\n'); fo.flush(); new.append(rec)
    del Ts
    if (g0 // G) % 10 == 0: log('GROUP', g0 // G, grp[-1], 'r', new[-1]['rank'])
chk = []
for rec in [new[0], new[len(new) // 2], new[-1]]:
    j, k = rec['jk']; T = next(build_group([tuple(rec['x'])])); wf, Vf = sl.eigh(T, check_finite=False); r = rec['rank']
    sr_ = (wf[-r:-1] / wf[-1]) ** 7; Zdr = -(Vf[:, -r:-1] * sr_) @ Vf[:, -r:-1].conj().T + C0c * np.outer(Vf[:, -1], Vf[:, -1].conj())
    s = (wf[:-1] / wf[-1]) ** 7; Zd = -(Vf[:, :-1] * s) @ Vf[:, :-1].conj().T + C0c * np.outer(Vf[:, -1], Vf[:, -1].conj()); del Vf
    F = np.load(f'{RD}/p_{j}_{k}.npy'); w = F[0].real; V = F[1:]; sr = (w[:-1] / w[-1]) ** 7
    Zr = -(V[:, :-1] * sr) @ V[:, :-1].conj().T + C0c * np.outer(V[:, -1], V[:, -1].conj())
    chk.append(dict(jk=[j, k], rank=r, drift_same_rank_F=float(np.linalg.norm(Zdr - Zr)), dense_full_vs_lowrank_F=float(np.linalg.norm(Zd - Zr)), tail_bound=rec['tailF_bound'])); log('DRIFT', json.dumps(chk[-1]))
allr = [json.loads(l) for l in open(fr)]
import resource
out = dict(label='legacy re-certification with Lemma S; rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', n_legacy=len(leg), n_recert=len(allr), rank_min=min(r['rank'] for r in allr), rank_max=max(r['rank'] for r in allr), rank_mean=float(np.mean([r['rank'] for r in allr])),
    max_tailF_bound=max(r['tailF_bound'] for r in allr), chol_all=all(r['chol'] for r in allr), K128_fallback=sum(r['K'] == K2 for r in allr), drift=chk, maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a93_recert.json'), 'w'), indent=1); log('RECERT', json.dumps({k: v for k, v in out.items() if k != 'drift'}))
