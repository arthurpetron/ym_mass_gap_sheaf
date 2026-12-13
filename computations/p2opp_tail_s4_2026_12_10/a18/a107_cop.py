"""A107 (copy of a106_cop.py, scratch /tmp/ym35/a107)  A106 (a105_cop.py with MODE=B25: cumulative rows 13-block |b|inf<=2 and 25-block |b|inf<=3, scratch /tmp/ym35/a106).  A105 (a102_cop.py; same as a101_cop.py with MODE=B5|B13 and /tmp/ym35/a105 scratch). A100 (a100_cop.py; derived from a99_cop.py, only5 mode of a98_shell.py): block-shell decomposition of the destructive interference at dm = p_c.
Reads Y_b = d0^2 Z_b(p_c) (m_b x m_b, A97 a97_zall.py scratch /tmp/ym35/a97/Y_<b>.npy; b00 block: Y_b = d0^2 Z_b00 via 7-pt FD; others: -d0^2 T^7/l0^7).
Cumulative shells by |b|_inf (b = block key), exact psi-Fourier c_F / c_op (A95 pipeline, same as a97_cop.py), plus b00 + single (+-1,+-1) blocks and a greedy leave-one-out of the strongest. U(1)-false, rigorous* (float)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a96_common import *
t00 = time.time(); YD = None; sys.stdout.reconfigure(line_buffering=True); TAG = os.environ.get('A98TAG', 'dm')
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
nbk = len(keys); blk = {}
for b in range(nbk):
    mm_ = sizes[b]; Ib_ = BL.BLK[keys[b]]; A4b = np.array(np.unravel_index(Ib_, (dq,) * 4)); rest_ = [a for a in range(4) if a != S0]
    ro_ = np.ravel_multi_index(A4b[rest_], (dq,) * 3); blk[b] = (sp.csr_matrix((np.ones(mm_), (ro_, np.arange(mm_))), shape=(n, mm_)), A4b[S0], kh[Ib_])
def Hpart(bs, psi, ph=None):
    ph = phis_q(np.array([np.sin(psi), 0, np.cos(psi), 0]))[0]; Hr = np.zeros((n, n)); Hi = np.zeros((n, n))
    for b in bs:
        Y = np.load(f'{YD}/Y_{b}.npy'); Rb, ssb, khb = blk[b]; va = ph[ssb] * khb; N_ = (va[:, None] * Y) * va.conj()[None, :]; del Y
        for P_, Hh in ((np.ascontiguousarray(N_.real), Hr), (np.ascontiguousarray(N_.imag), Hi)):
            X = Rb @ P_; Hh += np.ascontiguousarray((Rb @ np.ascontiguousarray(X.T)).T); del X
        del N_
    return Hr, Hi
def Cof(bs):
    C = np.empty((9, 2, R1, R1, R1))
    for j, p in enumerate(PSI):
        Hr, Hi = Hpart(bs, p); C[j, 0] = compress(Hr); C[j, 1] = compress(Hi); del Hr, Hi
    return C
def cop_of(C, tag):
    Ch = fourier(C); rec = {}
    cF0 = math.sqrt(nrm2(Ch[0])); cFm = [math.sqrt(sum(nrm2(Ch[(t, mm)]) for t in ('c', 's'))) for mm in range(1, 5)]; rec['cF'] = cF0 + sum(cFm); rec['cF_psi0_G'] = float(np.sqrt(nrm2(C[0])))
    terms = []
    for ti in range(5):
        mats = [Ch[0]] if ti == 0 else [Ch[('c', ti)], Ch[('s', ti)]]
        paths = [write_mats(c, tag + str(j)) for j, c in enumerate(mats)]; lam, res = lam_sumsq(paths); terms.append(math.sqrt(max(lam, 0.0)))
        for a, b in paths: os.remove(a); os.remove(b)
    rec['c_op'] = sum(terms); rec['op_terms'] = terms; return rec
binf = {b: max(abs(keys[b][0]), abs(keys[b][1])) for b in range(nbk)}
corner = [b for b in range(nbk) if abs(keys[b][0]) == 1 and abs(keys[b][1]) == 1]; sh2 = [b for b in range(nbk) if binf[b] == 2]; sh3 = [b for b in range(nbk) if binf[b] == 3]
SK5 = os.environ.get('SKIP5', '0') == '1'; TAGP = os.environ['TAG']; OUTALL = {}
for COMP in os.environ.get('COMPS', 'D000 D001 D011 D111').split():
    YD = f'/tmp/ym35/a107/{TAGP}/{COMP}'; out = dict(label='rigorous* (float), U(1)-false', tag=TAGP, comp=COMP, shell_rows=[]); Cacc = Cof([b00]); done = {b00}
    MODE = os.environ.get('MODE', 'B5'); shells = [('b00+(+-1,+-1)', [b00] + corner)] if MODE == 'B5' else ([('13-block |b|inf<=2', [b00] + corner + sh2)] if MODE == 'B13' else [('13-block |b|inf<=2', [b00] + corner + sh2), ('25-block |b|inf<=3', [b00] + corner + sh2 + sh3)])
    for name, bs in shells:
        new = [b for b in bs if b not in done]
        if new: Cacc = Cacc + Cof(new); done.update(new)
        assert done == set(bs); r = cop_of(Cacc, 'sh'); r['name'] = name; r['nblocks'] = len(bs); out['shell_rows'].append(r); log(TAGP, COMP, name, json.dumps(r))
    out['wall_s'] = time.time() - t00; json.dump(out, open(os.path.join(HERE, f'a107_cop_{TAGP}_{COMP}_{MODE}.json'), 'w'), indent=1)
log('DONE')
