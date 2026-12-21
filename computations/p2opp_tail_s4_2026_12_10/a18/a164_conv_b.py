"""Addendum 164 Part 1 (a164_conv_b.py): close convention (b) -- binary64 transport M = kop(u_left(dl)) --
completely in 128-bit arb on BOTH C1 and C1+ (all grid angles j in mats.jsonl + all corner angles j in {0,1,2,4,6,8}).
U(1)-false; rigorous (verified binary64 + arb)."""
import os, sys, json, math, time, gc, resource
import numpy as np
from flint import arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
H2 = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'
sys.path.insert(0, H2)

os.environ.setdefault('BTAG', 'a112_01')
os.environ.setdefault('DATA25', '/tmp/ym35/a112/k01')

from a114_lib import u_left
from a147_vf import fro_ub, nb_ub, gamA, cdot, up, lo, U, SAFE

ctx.prec = 128
PI = math.pi
d = 14
n = 2744
t0 = time.time()

def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, f'{time.time()-t0:.1f}s rss={rss()}MiB memavail={mem()}MiB', flush=True)

def u_exact_arb(dl_arb):
    """Exact 14x14 real orthogonal representation u_exact(dl) = diag(1, I_2 x U(dl), I_3 x D^2(dl)) in arb."""
    c = dl_arb.cos()
    s = dl_arb.sin()
    U1 = [[c, -s], [s, c]]
    s2 = arb(2).sqrt()
    inv_s2 = arb(1) / s2
    iso = [
        [arb(1), arb(0), arb(0)],
        [arb(0), inv_s2, arb(0)],
        [arb(0), inv_s2, arb(0)],
        [arb(0), arb(0), arb(1)],
    ]
    # K = U1 (x) U1 (4x4)
    K = [[U1[i // 2][j // 2] * U1[i % 2][j % 2] for j in range(4)] for i in range(4)]
    # D2 = iso^T K iso (3x3)
    D2 = [[sum((iso[i][p] * K[i][j] * iso[j][q] for i in range(4) for j in range(4)), arb(0))
           for q in range(3)] for p in range(3)]
    u = [[arb(0) for _ in range(14)] for _ in range(14)]
    u[0][0] = arb(1)
    # spin 1/2: I_2 (x) U1
    for a in range(2):
        for r in range(2):
            for col in range(2):
                u[1 + 2 * a + r][1 + 2 * a + col] = U1[r][col]
    # spin 1: I_3 (x) D2
    for a in range(3):
        for r in range(3):
            for col in range(3):
                u[5 + 3 * a + r][5 + 3 * a + col] = D2[r][col]
    return u

def orth_dev_arb(X):
    """Rigorous arb bound on ||X^T X - I||_F and 1 + ||X^T X - I||_F."""
    m = X.shape[0]
    fx = arb(fro_ub(X))
    G = X.T @ X
    G[np.diag_indices(m)] -= 1.0
    dev = arb(fro_ub(G)) + (cdot(m) * fx * fx + 2 * arb(U) * (fx * fx + arb(m).sqrt())) * SAFE
    del G
    return up(1 + dev), up(dev)

def main():
    log('start a164_conv_b')
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz'))
    Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)]))
    npl = int(Z['Q0'].shape[1] + Z['Q1'].shape[1])
    del Z; gc.collect()

    fQ = arb(fro_ub(Q))
    aQ = arb(nb_ub(Q)[2])
    q2_f, dQ_orth_f = orth_dev_arb(Q)
    q2 = arb(q2_f)
    qn = q2.sqrt()
    dQ_orth = arb(dQ_orth_f)
    orth_M_ex_Q = up(dQ_orth * (2 + dQ_orth))
    log('Q stats:', f'fQ={up(fQ):.4f} aQ={up(aQ):.4f} dQ_orth={dQ_orth_f:.3e}')

    # Collect all unique j values from C1 and C1+ mats.jsonl plus corner integers
    j_map = {}
    for cell, p in [('C1', '/tmp/ym35/a155f/mats.jsonl'), ('C1plus', '/tmp/ym35/c1p/a155f/mats.jsonl')]:
        for line in open(p):
            rec = json.loads(line)
            jr = round(rec['j'], 12)
            j_map.setdefault(jr, []).append((cell, rec['j']))
    for jc in (0, 1, 2, 4, 6, 8):
        j_map.setdefault(float(jc), []).append(('corner', float(jc)))

    # Unique exact float j values (C1 and C1+ may differ in 1e-16 rounding of 1/11 etc. — handle every distinct float!)
    unique_js = sorted(set(v[1] for lst in j_map.values() for v in lst))
    log(f'total distinct float j values across C1, C1+, corners: {len(unique_js)}')

    g14 = gamA(14)
    gN = gamA(n)
    T0 = Q.reshape(d, d, d, n)

    per_j = {}
    max_dM_2 = 0.0
    max_dM_F = 0.0
    max_du_F = 0.0
    max_orth_u = 0.0
    max_koff = 0.0
    max_kop_round = 0.0

    for idx_j, j in enumerate(unique_js):
        dl_arb = arb(j) * arb.pi() / 16
        u_ex = u_exact_arb(dl_arb)
        # Verify u_ex exact orthogonality in arb
        orth_u_sq = arb(0)
        for r in range(14):
            for c_ in range(14):
                val = sum((u_ex[k][r] * u_ex[k][c_] for k in range(14)), arb(0))
                if r == c_: val -= 1
                orth_u_sq += val * val
        orth_u = up(arb(max(up(orth_u_sq), 0.0)).sqrt())
        max_orth_u = max(max_orth_u, orth_u)

        # Float u_left(j * PI / 16)
        u_fl, u_info = u_left(j * PI / 16)
        du_sq = arb(0)
        for r in range(14):
            for c_ in range(14):
                diff = arb(float(u_fl[r, c_])) - u_ex[r][c_]
                du_sq += diff * diff
        du_F = du_sq.sqrt()
        du_2 = du_F  # ||du||_2 <= ||du||_F
        nu_2 = 1 + du_2
        nu_F = arb(fro_ub(u_fl))
        au = arb(nb_ub(u_fl)[2])

        # Telescoping bounds for u_fl^{(x)3} - u_ex^{(x)3}
        dU3_2 = du_2 * (nu_2 * nu_2 + nu_2 + 1)
        dU3_F = du_F * (nu_F * nu_F + nu_F * arb(14).sqrt() + 14)

        # Exact kop(u_fl) steps with intermediate Frobenius norms
        T1 = np.einsum('ia,ajk...->ijk...', u_fl, T0)
        fT1 = arb(fro_ub(T1))
        T2 = np.einsum('jb,ibk...->ijk...', u_fl, T1); del T1
        fT2 = arb(fro_ub(T2))
        T3 = np.einsum('kc,ijc...->ijk...', u_fl, T2); del T2
        fT3 = arb(fro_ub(T3))
        M_raw = Q.T @ T3.reshape(n, n); del T3
        k1 = arb(fro_ub(np.ascontiguousarray(M_raw[:npl, npl:])))
        k2 = arb(fro_ub(np.ascontiguousarray(M_raw[npl:, :npl])))
        fKoff = (k1 * k1 + k2 * k2).sqrt()
        del M_raw; gc.collect()

        # Rigorous IEEE-754 rounding of kop(u_fl)
        e_T3 = g14 * au * (nu_2 * nu_2 * fQ + nu_2 * fT1 + fT2)
        e_kop_round = qn * e_T3 + gN * aQ * fT3

        dM_2 = up((fKoff + e_kop_round + q2 * dU3_2) * SAFE)
        dM_F = up((fKoff + e_kop_round + q2 * dU3_F) * SAFE)

        max_dM_2 = max(max_dM_2, dM_2)
        max_dM_F = max(max_dM_F, dM_F)
        max_du_F = max(max_du_F, up(du_F))
        max_koff = max(max_koff, up(fKoff))
        max_kop_round = max(max_kop_round, up(e_kop_round))

        per_j[repr(j)] = dict(
            j=j,
            jr=round(j, 12),
            u_fit_err=u_info['fit_err'],
            u_imag=u_info['u_imag'],
            u_ex_orth_arb=orth_u,
            du_F_ub=up(du_F),
            dU3_2_ub=up(dU3_2),
            dU3_F_ub=up(dU3_F),
            fKoff_ub=up(fKoff),
            e_kop_round_ub=up(e_kop_round),
            dM_2_ub=dM_2,
            dM_F_ub=dM_F,
        )
        if (idx_j + 1) % 10 == 0 or idx_j == len(unique_js) - 1:
            log(f'  done {idx_j+1}/{len(unique_js)} j={j:.6f} dM_2={dM_2:.3e} du_F={up(du_F):.3e} koff={up(fKoff):.3e}')

    out = dict(
        addendum=164,
        part='convention_b',
        tag='U(1)-false; rigorous (verified binary64 + arb, 128-bit)',
        n_unique_j=len(unique_js),
        Q_stats=dict(fro_Q=up(fQ), aQ=up(aQ), q2_ub=q2_f, dQ_orth_ub=dQ_orth_f, M_ex_Q_orth_ub=orth_M_ex_Q),
        summary=dict(
            max_u_ex_orth_arb=max_orth_u,
            max_du_F_ub=max_du_F,
            max_fKoff_ub=max_koff,
            max_e_kop_round_ub=max_kop_round,
            max_dM_2_ub=max_dM_2,
            max_dM_F_ub=max_dM_F,
            M_ex_Q_orth_ub=orth_M_ex_Q,
            M_ex_exactQ_orth=0.0,
        ),
        per_j=per_j,
        peak_rss_MiB=rss(),
        generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'),
    )
    out_path = os.path.join(HERE, 'a164_conv_b.json')
    json.dump(out, open(out_path, 'w'), indent=1)
    log('SAVED', out_path, json.dumps(out['summary']))

if __name__ == '__main__':
    main()
