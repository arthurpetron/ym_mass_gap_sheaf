"""A88 Goal 1a (a88_sym.py): 4 -> 2 reduction of the (+-1,+-1) blocks (and of ALL non-b00 blocks, Q -> -Q pairing).  U(1)-false.
LEMMA (C-T pairing, proved modulo the finite data identity (D) checked below):
  Notation: T_b(z) = sum_q e^{i q.z} A_q[b] (block b = (Q_L,Q_R) of the A61 harmonic expansion, z in C^2), built by a62_common harm_list/image, i.e. by construction
  A_{g q}[b] = P_g A_q[g^{-1} b] P_g^T for the 8 D4 elements g (signed permutations P_g, real orthogonal; A56/A62 block maps).
  (C) The central element c = (rotation by pi) of D4 acts by q -> -q and maps block (Q_L,Q_R) -> (-Q_L,-Q_R):  A_{-q}[b] = P_c A_q[-b] P_c^T.
  (D) Transpose identity: A_{-q}[b] = A_q[b]^T for every harmonic q of block b (equivalently, with real-axis Hermiticity A_{-q} = A_q^dagger, every A_q[b] is REAL).
  Then T_b(z) = sum_q e^{iq.z} P_c A_{-q}[-b] P_c^T = P_c ( sum_q e^{iq.z} A_q[-b]^T ) P_c^T = P_c T_{-b}(z)^T P_c^T     (EXACT, every z in C^2).
  Hence T_b(z) and T_{-b}(z) have the same eigenvalues (with multiplicity), the same singular values, the same ||.||_2 / ||.||_F, and (differentiating in z) the same
  derivative norms; so every bound of the A87 plain-Weyl lemma (C_b, Delta_b, ub) is IDENTICAL for b and -b: certifying (1,1) and (1,-1) certifies all four (+-1,+-1).
  This also pairs the 144 non-b00 blocks into 72 Q -> -Q orbits (b = -b only for b00).
Checks: (D) exactly on the stored data for all harmonics of the blocks tested (max |Im A_q|, max |A_{-q} - A_q^T|); (C) via the D4 block map; numerical identity at the generic
complex point z = (0.73 + 0.17i, 0.41 - 0.13i): ||T_b - P_c T_{-b}^T P_c^T||, sorted singular values and sorted eigenvalues of b vs -b.  Float labels: data identity exact/float; spectra rigorous* (float) numeric agreement."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
t00 = time.time()
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
kid = {tuple(k): i for i, k in enumerate(keys)}
gc = [gi for gi, (p, e, f) in enumerate(GL) if f((1, 2)) == (-1, -2)]; assert len(gc) == 1; gc = gc[0]
# (C) block map of the central element
cmap_ok = all(keys[BM[gc][b][0]][0] == -keys[b][0] and keys[BM[gc][b][0]][1] == -keys[b][1] for b in range(len(keys)))
log('central element', gc, 'maps every block b -> -b:', cmap_ok)
def Pmat(b):   # image(gc, r, b) = P A[src] P^T with P[pl[i], i] = sg[i]
    src, pl, sg = BM[gc][b]; return src, pl, sg
z = (0.73, 0.41, 0.17, -0.13)
def T_at(b, z):
    m = sizes[b]; T = np.zeros((m, m), complex)
    for q, r, gi in harm_list(b): T += np.exp(1j * (q[0] * (z[0] + 1j * z[2]) + q[1] * (z[1] + 1j * z[3]))) * image(gi, r, b)
    return T
def dcheck(b):
    HLb = harm_list(b); byq = {}
    for q, r, gi in HLb: byq.setdefault(tuple(q), []).append((r, gi))
    imax = 0.0; tmax = 0.0; npairs = 0
    for q in byq:
        if q < (-q[0], -q[1]): continue
        Aq = sum(image(gi, r, b) for r, gi in byq[q]); Am = sum(image(gi, r, b) for r, gi in byq[(-q[0], -q[1])])
        imax = max(imax, float(np.abs(Aq.imag).max()), float(np.abs(Am.imag).max())); tmax = max(tmax, float(np.abs(Am - Aq.T).max())); npairs += 1; del Aq, Am
    return dict(n_harm=len(HLb), n_q=len(byq), pairs_checked=npairs, max_abs_imag=imax, max_transpose_defect=tmax)
res = dict(central_element=gc, central_maps_b_to_minus_b=bool(cmap_ok), z=list(z), blocks={})
TEST = [(1, 1), (1, -1)] + [tuple(keys[b]) for b in (7, 40, 90)]
for k in TEST:
    b = kid[k]; mb = kid[(-k[0], -k[1])]; src, pl, sg = Pmat(b); assert src == mb
    D_b = dcheck(b); D_mb = dcheck(mb)
    Tb = T_at(b, z); Tm = T_at(mb, z); m = sizes[b]
    PTP = np.empty_like(Tm); PTP[np.ix_(pl, pl)] = sg[:, None] * Tm.T * sg[None, :]
    ident = float(np.abs(Tb - PTP).max() / np.abs(Tb).max())
    sb = np.linalg.svd(Tb, compute_uv=False); sm = np.linalg.svd(Tm, compute_uv=False); sv = float(np.abs(sb - sm).max() / sb[0])
    eb = np.linalg.eigvals(Tb); em = np.linalg.eigvals(Tm)
    eb = eb[np.lexsort((eb.imag.round(9), eb.real.round(9)))]; em = em[np.lexsort((em.imag.round(9), em.real.round(9)))]
    from scipy.optimize import linear_sum_assignment
    C = np.abs(eb[:, None] - em[None, :]) if m <= 1300 else None; ri, ci = linear_sum_assignment(C); ev = float(C[ri, ci].max() / np.abs(eb).max()); del C
    # same-block control: is T_b(z) similar to T_b(z)^T trivially? (it is); also check (1,1) vs (1,-1) are NOT equal (different orbit)
    res['blocks'][str(k)] = dict(b=b, minus_b=mb, m=m, D_b=D_b, D_minus_b=D_mb, rel_identity_defect=ident, rel_sv_diff=sv, rel_eig_diff_matched=ev, norm2=float(sb[0]), rho=float(np.abs(eb).max()))
    log('BLOCK', k, json.dumps(res['blocks'][str(k)])); del Tb, Tm, PTP
# control: (1,1) vs (1,-1) at z differ (they are related by gR only with z1 -> -z1)
import resource
res['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024; res['wall_s'] = time.time() - t00
res['label'] = 'lemma proved given (D); (D) checked on stored float data; spectra agreement rigorous* (float) numeric; U(1)-false'
json.dump(res, open(os.path.join(HERE, 'a88_sym.json'), 'w'), indent=1); log('SYM_DONE')
