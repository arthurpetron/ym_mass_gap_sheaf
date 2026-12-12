import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sys; from a95_common import *
FOUR = '/tmp/ym35/a87/four'
def Zof(j, k):
    F = np.load(f'{FOUR}/p_{j}_{k}.npy'); w = F[0].real; r = len(w); s = -(w / w[-1]) ** 7; s[-1] = C0c; V = F[1:]; return (V * s[None, :]) @ V.conj().T
t=time.time(); Z = Zof(38, 38); print('Z', Z.shape, 'herm err', np.abs(Z - Z.conj().T).max(), 'max', np.abs(Z).max(), 'imag', np.abs(Z.imag).max(), 'sym err', np.abs(Z-Z.T).max(), time.time()-t, flush=True)
print('n', n, 'm', m, 'S0', S0, 'ro range', RO.min(), RO.max(), 'Pi1 rank', Bc.shape[1])
for psi in (0.0, 0.7):
    t = time.time(); H = Hof(Z, psi); t1 = time.time() - t; print('H', t1, 'herm err', np.abs(H - H.conj().T).max(), 'imag', np.abs(H.imag).max(), flush=True)
    t = time.time(); Gr = PVr(H.real); t2 = time.time() - t; t = time.time(); Gi = PVr(H.imag); print('PV', t2, time.time() - t, 'Gr sym', np.abs(Gr - Gr.T).max(), 'Gi asym', np.abs(Gi + Gi.T).max(), 'Gi max', np.abs(Gi).max(), flush=True)
    t = time.time(); G = Gr + 1j * Gi; e = np.linalg.eigvalsh(G); print('eigh complex', time.time() - t, 'op', max(abs(e[0]), abs(e[-1])), 'rss', rss(), 'memav', memav(), flush=True)
    # A71 route (K-real rotation) for comparison
    t = time.time(); Gk, lk = C25.kreal(Gr, Gi); ek = np.linalg.eigvalsh(0.5 * (Gk + Gk.T)); print('kreal', time.time() - t, 'op', max(abs(ek[0]), abs(ek[-1])), 'leak', lk, flush=True)
    # Q-block structure
    Qm = C25.Q; Gq = Qm.T @ Gr @ Qm; nb = C25.NB; o = np.cumsum([0] + nb); off = 0.0
    for a in range(4):
        for b in range(4):
            if a != b: off += np.linalg.norm(Gq[o[a]:o[a+1], o[b]:o[b+1]]) ** 2
    print('Q-block offdiag rel (real part)', math.sqrt(off) / np.linalg.norm(Gq), flush=True)
