# PORTED by cellchain/port.py from ../a143_tasks.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A143 (a143_tasks.py).  U(1)-false.
Stages:
  sum8          : summarise the A142 8 x 8 subcell journal /tmp/ym35/a142/sub_8.jsonl (read-only) into a142_sub8.json (A142 schema) and the
                  full-C1 verdict for lam_max(P_V(2N)) <= tau/n (rigorous* (float64), per A142 sec. 3) into a143_tasks.json['sub8'].
  regen JA JB j s0 s1 : regenerate ONE A140 multi-affine corner block Y (a140_psi_term.stage_layer4 code path, read-only inputs) and save its PP part
                  to /tmp/ym35/a143/Ypp_<tag>.npy; float op-norm cert recomputed and compared with the A140 journal value.
  arb tag       : arb certificate (python-flint, prec 53) of lam_min(mu I -+ Y_PP) for mu = the A140 float op-norm certificate:
                  A - s I = L L^T + E with L the float Cholesky factor of A - s I, E enclosed in arb (A built in arb from the binary64 Y and mu),
                  so lam_min(A) >= s - ||E||_F (proved; ||E||_2 <= ||E||_F, Weyl), with ||E||_F^2 bounded above entrywise by (|mid| + rad)^2.
                  Hence ||Y_PP||_op <= mu - min(lb_+, lb_-) rigorously (rigorous (arb), given Y's binary64 entries as exact inputs)."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE); OD = f'{K.sd("a143")}'; os.makedirs(OD, exist_ok=True); t00 = time.time()
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
out = K.out('a143_tasks.json'); J = json.load(open(out)) if os.path.exists(out) else {}
st = sys.argv[1]
if st == 'sum8':
    TAUN = 3.1431e-5 / 2744; G = 8
    recs = {}
    for l in open(f'{K.sd("a142")}/sub_8.jsonl'):
        r = json.loads(l); recs[r['k']] = r
    R = [recs[k] for k in sorted(recs)]
    snap = dict(G=G, n_done=len(R), n_total=G * G, done=sorted(recs), max_bound_2N=max(r['bound_2N'] for r in R), tau_over_n=TAUN,
                min_mu_centre=min(r['min_mu'] for r in R), n_neg_at_subcell_centres=sum(r['n_neg_centre'] for r in R), min_lam0_lb=min(r['lam0_lb'] for r in R),
                max_n_possibly_negative=max(r['n_possibly_negative'] for r in R), wall_s_per_subcell=round(sum(r['wall_s'] for r in R) / len(R), 1),
                max_rss_MiB=max(r['rss'] for r in R), min_memavail_MiB=min(r['mem'] for r in R), records=R)
    json.dump(snap, open(K.out('a142_sub8.json'), 'w'), indent=1)
    fails = [dict(k=r['k'], ij=list(divmod(r['k'], G)), t=r['t'], deficit=r['bound_2N'] - TAUN) for r in R if not r['bound_2N'] < TAUN]
    arg = max(R, key=lambda r: r['bound_2N']); b = np.array([r['bound_2N'] for r in R])
    J['sub8'] = dict(n_done=len(R), complete=sorted(recs) == list(range(G * G)), max_bound_2N=float(b.max()), argmax_k=arg['k'], argmax_ij=list(divmod(arg['k'], G)),
                     min_bound_2N=float(b.min()), median_bound_2N=float(np.median(b)), tau_over_n=TAUN, ratio_max_over_tau_n=float(b.max() / TAUN),
                     min_slack_G_smooth_minus_G_poly=float(TAUN - b.max()), fails=fails, n_neg_centre_total=snap['n_neg_at_subcell_centres'],
                     min_lam0_lb=snap['min_lam0_lb'], min_mu_centre=snap['min_mu_centre'],
                     by_row_i_max=[float(max(recs[i * G + j]['bound_2N'] for j in range(G) if i * G + j in recs)) for i in range(G)],
                     by_col_j_max=[float(max(recs[i * G + j]['bound_2N'] for i in range(G) if i * G + j in recs)) for j in range(G)],
                     verdict=('G_poly <= G_smooth + 0 on all of C1, uniformly in psi (rigorous* (float64)): G_smooth >= G_poly + (tau/n - max B) I' if (not fails and sorted(recs) == list(range(G * G))) else 'INCOMPLETE or FAIL'))
    log(json.dumps({k: v for k, v in J['sub8'].items() if k not in ('by_row_i_max', 'by_col_j_max')}))
elif st == 'regen':
    import c140_psi_term as P, a116_lib as L6
    from a114_lib import kop, u_left
    JA, JB, j, sg = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), (int(sys.argv[5]), int(sys.argv[6])); tag = f'{JA}_{JB}_{j}_{sg[0]}_{sg[1]}'
    n = P.n; PI = math.pi
    C = K.corners(JA, JB)   # cellcfg: edge corners (weight 2) + interior corners (weight 1), same insertion order as the C1 original
    E, r = L6.basis(C); log('basis rank', r)
    ev = np.load(f'{P.AD}/ev.npy'); Pm = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{P.AD}/W.bin').reshape(n, n)
    dl = j * PI / 16; psi = PI / 2 + dl; M, kb = kop(u_left(dl)[0]); EW = np.ascontiguousarray((W.T @ (M.T @ E))[Pm]); del M, W, E
    c0 = [1.0 if f == 0 else (math.cos(f * psi) if 'cos' in P.MO[i] else math.sin(f * psi)) for i, f in enumerate(P.FR)]
    c1 = [0.0 if f == 0 else (-f * math.sin(f * psi) if 'cos' in P.MO[i] else f * math.cos(f * psi)) for i, f in enumerate(P.FR)]
    c2 = [-f * f * c0[i] for i, f in enumerate(P.FR)]
    G0 = np.zeros((n, n)); G1 = np.zeros((n, n)); G2 = np.zeros((n, n))
    for k in P.AFF:
        w = sg[0] ** k[0] * sg[1] ** k[1]
        for i in range(9):
            Mi = P.read_mode(k, i); G0 += (w * c0[i]) * Mi; G1 += (w * c1[i]) * Mi; G2 += (w * c2[i]) * Mi; del Mi
    Dg = G2 + 2 * P.ad(G1) + P.ad(P.ad(G0)); del G0, G1, G2
    Y = EW.T @ (Dg @ EW); del Dg; Y = 0.5 * (Y + Y.T); Ypp = np.ascontiguousarray(Y[:r, :r]); del Y
    np.save(f'{OD}/Ypp_{tag}.npy', Ypp); cpp = L6.cert(Ypp)
    ref = [json.loads(l) for l in open(f'{K.sd("a140")}/aff_{JA}_{JB}.jsonl')]; ref = [x for x in ref if abs(x['j'] - j) < 1e-12 and tuple(x['s']) == sg]
    J.setdefault('regen', {})[tag] = dict(JA=JA, JB=JB, j=j, psi=psi, s=list(sg), rank=r, PP_cert_float=cpp[0], PP_lanczos=cpp[1], A140_PP=ref[0]['cR']['PP'] if ref else None,
                                          A140_rank=ref[0]['rank'] if ref else None, rel_diff=(abs(cpp[0] - ref[0]['cR']['PP']) / ref[0]['cR']['PP']) if ref else None, maxrss_MiB=rss(), memavail_MiB=mem(), wall_s=round(time.time() - t00, 1))
    log('regen', J['regen'][tag])
elif st == 'arb':
    import flint
    from flint import arb_mat, arb, ctx
    ctx.prec = 53; tag = sys.argv[2]; Y = np.load(f'{OD}/Ypp_{tag}.npy'); m = Y.shape[0]; mu = J['regen'][tag]['A140_PP']
    ev = np.linalg.eigvalsh(Y); res = dict(m=m, mu=mu, float_eig_min=float(ev[0]), float_eig_max=float(ev[-1]), float_opnorm=float(max(-ev[0], ev[-1])))
    def upper(x):   # float >= every point of the ball x
        return (abs(float(x.mid())) + float(x.rad())) * (1 + 2 ** -50) + 1e-300
    for sgn in (+1, -1):
        A = mu * np.eye(m) - sgn * Y; lf = float(np.linalg.eigvalsh(A)[0]); s = 0.5 * lf
        t = time.time(); L = np.linalg.cholesky(A - s * np.eye(m)); tch = time.time() - t
        t = time.time(); LTa = arb_mat(L.T.tolist()); fro2 = arb(0); BS = 128; amu = arb(mu); as_ = arb(s)
        for r0 in range(0, m, BS):
            r1 = min(m, r0 + BS); Ls = arb_mat(L[r0:r1].tolist()); P = Ls * LTa; Ys = Y[r0:r1]
            for i in range(r1 - r0):
                gi = r0 + i; row = Ys[i]
                for jx in range(m):
                    a = arb(float(-sgn * row[jx]))
                    if jx == gi: a = a + amu - as_
                    e = a - P[i, jx]; u = abs(e); fro2 += u * u
            del P, Ls
        frou = arb(upper(fro2)).sqrt(); frof = upper(frou); lb = arb(s) - arb(frof); lbf = float(lb.mid()) - float(lb.rad()) * (1 + 2 ** -50) - abs(float(lb.mid())) * 2 ** -51
        res['minus' if sgn > 0 else 'plus'] = dict(shift_s=s, float_lam_min=lf, E_fro_upper=frof, arb_lam_min_lb=lbf, certified_positive=bool(lb > 0),
                                                   t_chol=tch, t_arb=round(time.time() - t, 1))
        log('side', sgn, res['minus' if sgn > 0 else 'plus']); del LTa, L, A
    res['arb_opnorm_ub'] = mu - min(res['minus']['arb_lam_min_lb'], res['plus']['arb_lam_min_lb'])
    res['float_opnorm_vs_arb_ub'] = [res['float_opnorm'], res['arb_opnorm_ub']]; res['flint'] = flint.__version__; res['maxrss_MiB'] = rss(); res['memavail_MiB'] = mem()
    J.setdefault('arb', {})[tag] = res; log('arb', json.dumps(res))
J.setdefault('resources', {})[st] = dict(maxrss_MiB=rss(), memavail_MiB=mem(), wall_s=round(time.time() - t00, 2))
json.dump(J, open(out, 'w'), indent=1); print('DONE', flush=True)
