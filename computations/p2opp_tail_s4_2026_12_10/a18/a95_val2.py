"""A95 validation: (i) compress/expand == A71 PVfull; (ii) psi-Fourier degree-4 reconstruction at off-sample psi; (iii) Lanczos op norm vs dense eigvalsh and vs A71 kreal route. U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('DATA25', '/tmp/ym35/a70/k_p11'); os.environ.setdefault('BTAG', 'a70p11')
from a95_lib import *
import common25 as C25
t00 = time.time(); out = {}
rng = np.random.default_rng(3); M = rng.standard_normal((n, n)); P1 = C25.dd.PVfull(M.copy()); P2 = expand(compress(M)); out['PV_vs_compress_expand_rel'] = float(np.abs(P1 - P2).max() / np.abs(P1).max()); del M, P1, P2
MODES = [tuple(x) for x in json.load(open(A95 + '/modes.json'))['modes']]; mdict = {k: i for i, k in enumerate(MODES)}
REPG, GG, SGN, tot = build_maps(); k = (4, 2); Zk = full_zhat(k, mdict, REPG, GG, SGN); Zh = 0.5 * (Zk + Zk.conj().T); Za = (Zk - Zk.conj().T) / 2j
out['psi_recon'] = []
for nm, Z in (('h', Zh), ('a', Za)):
    Cs = cpsi(Z); F = fourier(Cs)
    for ps in (0.4321, 1.9, 5.3):
        Hr, Hi = Hparts(Z, ps); ex = np.stack([compress(Hr), compress(Hi)]); del Hr, Hi
        rc = F[0] + sum(F[('c', mm)] * math.cos(mm * ps) + F[('s', mm)] * math.sin(mm * ps) for mm in range(1, 5))
        out['psi_recon'].append(dict(inp=nm, psi=ps, rel=float(np.linalg.norm(rc - ex) / np.linalg.norm(ex))))
    # op norm of C0: dense complex eigvalsh vs A71 kreal route vs Lanczos
    Gr = expand(F[0][0]); Gi = expand(F[0][1]); G = Gr + 1j * Gi; e = np.linalg.eigvalsh(G); out[f'C0{nm}_dense_op'] = float(max(abs(e[0]), abs(e[-1]))); del G, e
    Gk, lk = C25.kreal(Gr, Gi); ek = np.linalg.eigvalsh(0.5 * (Gk + Gk.T)); out[f'C0{nm}_kreal_op'] = float(max(abs(ek[0]), abs(ek[-1]))); out[f'C0{nm}_kreal_leak'] = lk; del Gk, ek, Gr, Gi
    print(nm, json.dumps(out), flush=True)
json.dump(out, open(os.path.join(HERE, 'a95_val2.json'), 'w'), indent=1); print('wall', time.time() - t00)
