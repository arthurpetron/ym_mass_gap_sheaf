"""A97 Goal 1, stage 2 (a97_cop.py): exact sup_psi c_op / c_F of L_psi(Y) for Y = d0^2 Z at p_c: all 145 blocks (A74 definition: H(psi) = sum_b R_b (D_b Y_b D_b^+) R_b^T, G = PV H) vs b00 only (A87-A96 definition).
Reads /tmp/ym35/a97/Y_<b>.npy from a97_zall.py.  c_op = sum over psi-Fourier degrees 0..4 of sqrt(lambda_max(sum of squares)) (A95 pipeline).  U(1)-false, rigorous* (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a96_common import *
t00 = time.time()
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nbk = len(keys); Z0 = json.load(open(os.path.join(HERE, 'a97_zall.json')))
blk = {}
for b in range(nbk):
    mm_ = sizes[b]; Ib_ = BL.BLK[keys[b]]; A4b = np.array(np.unravel_index(Ib_, (dq,) * 4)); rest_ = [a for a in range(4) if a != S0]
    ro_ = np.ravel_multi_index(A4b[rest_], (dq,) * 3); blk[b] = (sp.csr_matrix((np.ones(mm_), (ro_, np.arange(mm_))), shape=(n, mm_)), A4b[S0], kh[Ib_])
def Hpart(bs, psi):
    ph = phis_q(np.array([np.sin(psi), 0, np.cos(psi), 0]))[0]; Hr = np.zeros((n, n)); Hi = np.zeros((n, n))
    for b in bs:
        Y = np.load(f'/tmp/ym35/a97/Y_{b}.npy'); Rb, ssb, khb = blk[b]; va = ph[ssb] * khb; N_ = (va[:, None] * Y) * va.conj()[None, :]; del Y
        for P_, Hh in ((np.ascontiguousarray(N_.real), Hr), (np.ascontiguousarray(N_.imag), Hi)):
            X = Rb @ P_; Hh += np.ascontiguousarray((Rb @ np.ascontiguousarray(X.T)).T); del X
        del N_
    return Hr, Hi
others = [b for b in range(nbk) if b != b00 and os.path.exists(f'/tmp/ym35/a97/Y_{b}.npy')]
C00 = np.empty((9, 2, R1, R1, R1)); Crest = np.empty((9, 2, R1, R1, R1))
for j, p in enumerate(PSI):
    Hr, Hi = Hpart([b00], p); C00[j, 0] = compress(Hr); C00[j, 1] = compress(Hi); del Hr, Hi
    Hr, Hi = Hpart(others, p); Crest[j, 0] = compress(Hr); Crest[j, 1] = compress(Hi); del Hr, Hi
    log('psi', j)
Call = C00 + Crest; out = dict(label='rigorous* (float), U(1)-false', blocks_used=len(others) + 1)
def cop_of(C, tag):
    Ch = fourier(C); rec = {}
    cF0 = math.sqrt(nrm2(Ch[0])); cFm = [math.sqrt(sum(nrm2(Ch[(t, mm)]) for t in ('c', 's'))) for mm in range(1, 5)]; rec['cF'] = cF0 + sum(cFm); rec['alias'] = [math.sqrt(sum(nrm2(Ch[(t, mm)]) for t in ('c', 's'))) for mm in range(5, 9)]
    terms = []
    for ti in range(5):
        mats = [Ch[0]] if ti == 0 else [Ch[('c', ti)], Ch[('s', ti)]]
        paths = [write_mats(c, tag + str(j)) for j, c in enumerate(mats)]; lam, res = lam_sumsq(paths); terms.append(math.sqrt(max(lam, 0.0)))
        for a, b in paths: os.remove(a); os.remove(b)
    rec['c_op'] = sum(terms); rec['op_terms'] = terms; log(tag, json.dumps(rec)); return rec
out['b00_only'] = cop_of(C00, 'z0'); out['all_blocks'] = cop_of(Call, 'za'); out['rest_only'] = cop_of(Crest, 'zr')
# Frobenius norms of the G coordinates (psi = 0): ||PV(W Y W^*)||_F
out['G_F_psi0'] = dict(b00=float(np.sqrt(nrm2(C00[0]))), rest=float(np.sqrt(nrm2(Crest[0]))), all=float(np.sqrt(nrm2(Call[0]))))
out['A74_c_op_d0sq'] = 1.139e-3; out['A96_c_op_H00_pc'] = 5.391e-3; out['wall_s'] = time.time() - t00
json.dump(out, open(os.path.join(HERE, 'a97_cop.json'), 'w'), indent=1); log('DONE', json.dumps(out))
