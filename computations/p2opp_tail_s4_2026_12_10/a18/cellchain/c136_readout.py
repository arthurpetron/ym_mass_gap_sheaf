# PORTED by cellchain/port.py from ../a136_readout.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A136 (a136_readout.py): K = 20 coefficient read-out of the A130 9-psi streaming accumulator (/tmp/ym35/a130/acc.bin, opened READ-ONLY).
Layout (A130): acc[kk][Lacc] float64, kk indexes state.json klist (219 pairs (k0, k1), k0 + k1 <= 20, entries are the real part of fft2/N^2 of G'_poly(z, psi) restricted to the
canonical torus nodes), Lacc = 5 Ld + 4 Lpm; psi-mode order A0, cos2, cos4, sin2, sin4 (even: packed upper triangles of the (+,+) then (-,-) blocks, Ld each) | cos1, cos3, sin1, sin3
(odd: full (+,-) block n+ x n-, Lpm each).  Basis = K-real basis Q rotated by W (eigenbasis of the involution U'(pi); +1 indices IP (n+ = 1480), -1 indices IM (n- = 1264)).
G'(z, psi) = A0 + sum_m cos_m cos(m psi) + sin_m sin(m psi) exactly (A128, degree-4 trig polynomial; A129 9-point psi-DFT).
Stages (strictly serial, run under run18.sh):
  norms        : stream every (k, mode): Frobenius norm and max-abs (full symmetric / (+,-) block), -> /tmp/ym35/a136/norms.npz (219 x 9 x 2) + stage_norms.json
  tail         : K = 20 Cauchy tail per direction (pairs of the 18x18 grid with k0 + k1 > 20, M = 1.0678e3, rho = pi/24, delta = pi/128), e-cost, and the A127 E2D recomputed from the
                 a127_cert.out log (all 320 pairs) vs the K = 20 truncation (kept pairs from the log + tail) -> stage_tail.json
  pi2 KLIST    : (env A136_OP=1 also records the spectral norms of the PP/PQ/QQ blocks, to compare with the certified a127 cR upper bounds)
  pi2 KLIST    : at psi = pi/2 (A0 - cos2 + cos4 + sin1 - sin3), rotate with W, project with E (H = E^T G E, A126/A127), symmetrize, Frobenius norms of the PP/PQ/QQ blocks vs the A127 log
                 (how == frob: cR must match; how == chol: cR <= Frobenius), max-abs vs a127 max_abs_coef -> stage_pi2.json
  summary      : merge stage_*.json -> a136_readout.json (in a18/).
rigorous* (float64) readout of accumulated numerics; no new certificate.  U(1)-false."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource, re
import cellcfg as K; HERE = K.A18; PI = math.pi
AD = f'{K.AD}'; OD = f'{K.sd("a136")}'; os.makedirs(OD, exist_ok=True); t00 = time.time(); n = 2744; NN = K.NN; delta = K.DELTA; rho = K.RHO; s = K.S
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']; NEV = 5
st = json.load(open(f'{AD}/state.json')); KL = [tuple(k) for k in st['klist']]; NK = len(KL); Ld, Lpm, Lacc, npp, nmm = st['Ld'], st['Lpm'], st['Lacc'], st['n_plus'], st['n_minus']
LPP = npp * (npp + 1) // 2
def read_k(kk):
    return np.fromfile(f'{AD}/acc.bin', count=Lacc, offset=kk * Lacc * 8)   # read-only; one k = 135.7 MB
def mode_seg(buf, j):
    if j < NEV: return buf[j * Ld:(j + 1) * Ld]
    o = NEV * Ld + (j - NEV) * Lpm; return buf[o:o + Lpm]
def diag_idx(m): i = np.arange(m); return i * m - i * (i - 1) // 2
def stage_norms():
    assert len(st['done_ranks']) == 164 and st['pending'] is None and not st['staged'], 'accumulator not complete'
    dP, dM = diag_idx(npp), diag_idx(nmm); out = np.zeros((NK, 9, 2))
    for kk in range(NK):
        buf = read_k(kk)
        for j in range(9):
            seg = mode_seg(buf, j)
            if j < NEV:
                P, M = seg[:LPP], seg[LPP:]; f2 = 2 * (P @ P) - (P[dP] @ P[dP]) + 2 * (M @ M) - (M[dM] @ M[dM]); mx = max(np.abs(P).max(), np.abs(M).max())
            else: f2 = seg @ seg; mx = np.abs(seg).max()
            out[kk, j] = (math.sqrt(max(f2, 0.0)), mx)
        del buf
        if kk % 20 == 0: log('norms k', kk, KL[kk])
    np.savez(f'{OD}/norms.npz', klist=np.array(KL), modes=np.array(MO), fro_max=out)
    res = dict(n_k=NK, modes=MO, per_mode=dict((MO[j], dict(max_fro=float(out[:, j, 0].max()), argmax_k=list(KL[int(out[:, j, 0].argmax())]), max_abs=float(out[:, j, 1].max()), fro_k00=float(out[KL.index((0, 0)), j, 0]))) for j in range(9)),
               n_nonfinite=int((~np.isfinite(out)).sum()), seconds=time.time() - t00)
    json.dump(res, open(f'{OD}/stage_norms.json', 'w'), indent=1); log('NORMS', json.dumps(res)[:1500])
def parse_a127():
    A = {}; rx = re.compile(r'^cert (\{.*?\}) [0-9.]+ s rss')
    for l in open(os.path.join(HERE, 'logs', 'a127_cert.out')):
        if l.startswith('cert {'):
            j, _ = json.JSONDecoder().raw_decode(l[5:]); A[(j['n0'], j['n1'])] = j
    return A
def stage_tail():
    M = K.M; tail = {0: 0.0, 1: 0.0}
    for k0 in range(NN):
        for k1 in range(NN):
            if k0 + k1 > 20:
                for j, kj in ((0, k0), (1, k1)):
                    if kj >= 2: tail[j] += kj * (kj - 1) * M * rho ** (-(k0 + k1)) * delta ** (k0 + k1 - 2)
    out = dict(tail_per_dir=tail, e_cost=s * s / 8 * (tail[0] + tail[1]), pairs_kept=NK, n_pairs_grid_total=NN * NN)
    A = parse_a127(); a127 = json.load(open(K.inp('a127_dft2d_cert.json'))); err = a127['err_per_dir']; out['n_a127_log_pairs'] = len(A)
    need = [(a, b) for a in range(NN) for b in range(NN) if not (a < 2 and b < 2)]
    if all(k in A for k in need):
        def E(keep):
            return {j: {B: err + sum(k[j] * (k[j] - 1) * A[k]['a'][B] * delta ** (k[j] - 2 + k[1 - j]) for k in need if k[j] >= 2 and keep(k)) for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)}
        Efull = E(lambda k: True); Ek20 = E(lambda k: k[0] + k[1] <= 20)
        out['E2D_from_log_full_vs_json_maxabs'] = max(abs(Efull[j][B] - a127['E2D'][str(j)][B]) for j in (0, 1) for B in ('PP', 'PQ', 'QQ'))
        out['E2D_K20_plus_tail'] = {str(j): {B: Ek20[j][B] + tail[j] for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)}
        out['E2D_K20_plus_tail_minus_full'] = {str(j): {B: Ek20[j][B] + tail[j] - Efull[j][B] for B in ('PP', 'PQ', 'QQ')} for j in (0, 1)}
        mA = a127['m']; L0 = a127['Lam']; ee = {B: s * s / 8 * (Ek20[0][B] + tail[0] + Ek20[1][B] + tail[1]) for B in ('PP', 'PQ', 'QQ')}
        out['e_K20'] = ee; out['e_full_a127'] = a127['e']; out['surplus_K20_at_pi2_from_logs'] = mA - ee['PP'] - ee['PQ'] ** 2 / (L0 - mA - ee['QQ']); out['surplus_a127'] = a127['surplus']
    json.dump(out, open(f'{OD}/stage_tail.json', 'w'), indent=1); log('TAIL', json.dumps(out))
def stage_pi2(ks):
    r = json.load(open(f'{K.E_JSON}'))['rank']; A = parse_a127(); a127 = json.load(open(K.inp('a127_dft2d_cert.json')))
    ev = np.load(f'{AD}/ev.npy'); IP = np.where(ev > 0)[0]; IM = np.where(ev < 0)[0]; P = np.concatenate([IP, IM])
    W = np.fromfile(f'{AD}/W.bin').reshape(n, n); E = np.fromfile(f'{K.E_BIN}').reshape(n, n); EW = (W.T @ E)[P]; del W, E; EW = np.ascontiguousarray(EW)
    log('EW built', EW.shape, 'r', r)
    wt = [1.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0]   # psi = pi/2: A0, cos2 = -1, cos4 = +1, sin2 = 0, sin4 = 0 | cos1 = 0, cos3 = 0, sin1 = +1, sin3 = -1
    assert abs(math.cos(PI) - (-1)) < 1e-15 and abs(math.sin(PI / 2) - 1) < 1e-15 and abs(math.sin(3 * PI / 2) + 1) < 1e-15
    TP = np.triu_indices(npp); TM = np.triu_indices(nmm); res = []
    for k in ks:
        kk = KL.index(k); buf = read_k(kk); G = np.zeros((n, n))
        for j in range(NEV):
            if wt[j] == 0: continue
            seg = mode_seg(buf, j); Pb = np.zeros((npp, npp)); Pb[TP] = seg[:LPP]; Mb = np.zeros((nmm, nmm)); Mb[TM] = seg[LPP:]
            G[:npp, :npp] += wt[j] * (Pb + Pb.T - np.diag(np.diag(Pb))); G[npp:, npp:] += wt[j] * (Mb + Mb.T - np.diag(np.diag(Mb))); del Pb, Mb
        for j in range(NEV, 9):
            if wt[j] == 0: continue
            B = mode_seg(buf, j).reshape(npp, nmm); G[:npp, npp:] += wt[j] * B; G[npp:, :npp] += wt[j] * B.T
        del buf
        C = EW.T @ (G @ EW); del G; asym = float(np.abs(C - C.T).max()); C = 0.5 * (C + C.T)
        row = dict(k=list(k), asym=asym, max_abs=float(np.abs(C).max())); fro = {nm: float(np.linalg.norm(Y)) for nm, Y in (('PP', C[:r, :r]), ('PQ', C[:r, r:]), ('QQ', C[r:, r:]))}; row['fro'] = fro
        if os.environ.get('A136_OP'):
            row['spec'] = dict(PP=float(np.abs(np.linalg.eigvalsh(C[:r, :r])).max()), QQ=float(np.abs(np.linalg.eigvalsh(C[r:, r:])).max()), PQ=float(np.linalg.svd(C[:r, r:], compute_uv=False)[0]))
        del C
        if k in A:
            ref = A[k]['cR']; how = A[k]['how']; row['a127_how'] = how; row['a127_cR'] = ref
            row['rel_diff'] = {nm: (fro[nm] - ref[nm]) / max(ref[nm], 1e-300) for nm in fro}
            row['frob_match'] = {nm: abs(fro[nm] - ref[nm]) / max(ref[nm], 1e-300) for nm in fro if how[nm] == 'frob'}
            row['chol_le_frob'] = {nm: ref[nm] <= fro[nm] * (1 + 1e-9) for nm in fro if how[nm] == 'chol'}
        res.append(row); log('pi2', json.dumps(row))
    out = dict(rank_r=r, a127_max_abs_coef=a127['max_abs_coef'], rows=res)
    out['max_frob_rel_discrepancy'] = max([v for x in res for v in x.get('frob_match', {}).values()] or [None]) if any('frob_match' in x and x['frob_match'] for x in res) else None
    out['k00_max_abs_vs_a127_max_abs_coef'] = next((x['max_abs'] - a127['max_abs_coef'] for x in res if x['k'] == [0, 0]), None)
    json.dump(out, open(f'{OD}/stage_pi2' + ('_op' if os.environ.get('A136_OP') else '') + '.json', 'w'), indent=1); log('PI2 done', json.dumps({k: v for k, v in out.items() if k != 'rows'}))
def summary():
    out = {}
    for nm in ('norms', 'tail', 'pi2', 'pi2_op'):
        f = f'{OD}/stage_{nm}.json'
        if os.path.exists(f): out[nm] = json.load(open(f))
    if 'pi2' in out:
        A = parse_a127(); rows = out['pi2']['rows']; fa = []; fw = []; fc = []
        for x in rows:
            k = tuple(x['k'])
            for nm, v in x.get('frob_match', {}).items(): d_ = abs(x['fro'][nm] - x['a127_cR'][nm]); fa.append(d_); fw.append(d_ * A[k]['weight']); fc.append(x['a127_cR'][nm])
        rep = dict(n_frob_entries=len(fa), frob_max_abs_diff=max(fa) if fa else None, frob_max_cR=max(fc) if fc else None, frob_weighted_diff_sum=sum(fw), frob_weighted_diff_max=max(fw) if fw else None,
                   chol_rows_cR_le_fro=all(all(x['chol_le_frob'].values()) for x in rows if x.get('chol_le_frob')), k00_max_abs_minus_a127_max_abs_coef=out['pi2']['k00_max_abs_vs_a127_max_abs_coef'],
                   max_asym=max(x['asym'] for x in rows))
        if 'pi2_op' in out:
            rr = [x['a127_cR'][k] / x['spec'][k] for x in out['pi2_op']['rows'] for k in x['spec']]; rep['spectral_vs_cR_ratio_min_max'] = [min(rr), max(rr)]; rep['spectral_k_checked'] = [x['k'] for x in out['pi2_op']['rows']]
        out['reproduction_at_psi_pi2'] = rep
    out['addendum'] = 136; out['tag'] = 'U(1)-false; rigorous* (float64) readout'; out['coef_store'] = f'{K.AD}/acc.bin (read-only; layout in the module docstring)'; out['compact_norm_table'] = f'{K.sd("a136")}/norms.npz (219 k x 9 modes x (Frobenius, max-abs))'
    json.dump(out, open(K.out('a136_readout.json'), 'w'), indent=1); log('SUMMARY written')
stage = sys.argv[1]
if stage == 'norms': stage_norms()
elif stage == 'tail': stage_tail()
elif stage == 'pi2': stage_pi2([tuple(int(x) for x in p.split(',')) for p in sys.argv[2:]])
elif stage == 'summary': summary()
