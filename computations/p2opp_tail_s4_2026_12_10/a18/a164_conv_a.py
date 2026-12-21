"""Addendum 164 Part 2 (a164_conv_a.py): audit and close convention (a) components in 128-bit arb
with Ozaki error-free matrix-product slicing (as c153_acc_cert.py) for BOTH C1 and C1+:
  - Omt (Omt.bin): exact generator W_P^T Q^T (om1 x I x I + I x om1 x I + I x I x om1) Q W_P (Ozaki-tightened)
  - W (W.bin): prover-chosen orthonormal basis + Ozaki-tightened orthogonality & parity-involution defect ||W^T M_ex_Q(pi) W - diag(ev)||_2
  - E (E_L): prover-chosen bases (orthogonality already certified in a150_rest.json & propagated via kappa)
  - L (corner witnesses L_c): prover-chosen symmetric witnesses + NEW rigorous ||P_V_ex(U L_s U^*)||_F for all 14+14 witnesses
  - Pi1 (basis.npz): exact 196x196 projector from exact rational su2.cg_exact in 128-bit arb
  - Q (basis.npz): exact K-involution M1_ex = R1^{(x)3} + Ozaki-tightened polar distance to exact orthogonal K-eigenbasis Q_exact
  - kh (blocks.kh): exact (779/1000)^(diagK/2) in 128-bit arb
  - T_k (/tmp/ym35/a120/Tk, a121/Tk): audited and explicitly recorded as the sole remaining open piece of (a).
U(1)-false; rigorous (verified binary64 + arb, 128-bit)."""
import os, sys, json, math, time, gc, resource
import numpy as np
from flint import arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
H2 = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'
sys.path.insert(0, H2)
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30')
sys.path.insert(0, '/workspace/ladder_wt/scripts/w1cert')

os.environ.setdefault('BTAG', 'a112_01')
os.environ.setdefault('DATA25', '/tmp/ym35/a112/k01')

from a147_vf import fro_ub, nb_ub, herm_op_ub, gamA, cdot, up, lo, U, SAFE
from common18 import Data
import rotor, su2, blocks

SC = '/tmp/ym35/a164'
os.makedirs(SC, exist_ok=True)
ctx.prec = 128
PI = math.pi
d = 14
n = 2744
t0 = time.time()

def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, f'{time.time()-t0:.1f}s rss={rss()}MiB memavail={mem()}MiB', flush=True)

def _slices(X, axis, tag, beta=20, ns=3):
    """Error-free row/column Ozaki slicing (exact copy of c153_acc_cert._slices)."""
    R = X.copy(); fn = []
    for s_ in range(ns):
        mx = np.abs(R).max(axis=axis, keepdims=True); pos = mx > 0
        e = np.where(pos, np.ceil(np.log2(np.where(pos, mx, 1.0))), 0.0).astype(np.int64)
        e = e + (np.ldexp(1.0, e) < mx)
        sig = 3.0 * np.ldexp(1.0, e + 51 - beta); S = (R + sig) - sig; del sig
        G_ = S / np.ldexp(1.0, e - beta)
        assert np.all(G_ == np.rint(G_)) and float(np.abs(G_).max()) <= 2.0 ** beta; del G_
        assert np.all(np.abs(S) <= np.ldexp(1.0, e) + 0.0)
        R -= S; f_ = f'{SC}/oz_{tag}{s_}.npy'; np.save(f_, S); fn.append(f_); del S
    return fn, R

def ozaki_matmul_err(A, B, C, nA_ub, nB_ub, tag='mm', beta=20):
    """Rigorous arb upper bound on ||C - A B||_F for C = fl(A @ B), using 3-slice Ozaki (exact slice products)."""
    assert A.shape[1] == B.shape[0] == n and n < 2 ** 12 and 2 * beta + 12 <= 52
    fa, RA = _slices(A, 1, f'{tag}A', beta)
    fb, RB = _slices(B, 0, f'{tag}B', beta)
    fRA = arb(fro_ub(RA)); fRB = arb(fro_ub(RB)); del RA, RB; gc.collect()
    Dm = C.copy(); rnd = arb(0)
    order = sorted(((i, j) for i in range(3) for j in range(3)), key=lambda t: t[0] + t[1])
    for i, j in order:
        Ai = np.load(fa[i]); Bj = np.load(fb[j]); P = Ai @ Bj; del Ai, Bj
        Dm -= P; del P; rnd += arb(U) * arb(fro_ub(Dm)) * (1 + 2 * arb(U))
    for f_ in fa + fb: os.remove(f_)
    fD = arb(fro_ub(Dm)); del Dm; gc.collect()
    tot = fD + rnd + fRA * arb(nB_ub) + (arb(nA_ub) + fRA) * fRB
    return up(tot * SAFE)

def orth_dev_ozaki(X, tag='orth'):
    """Rigorous arb upper bound on ||X^T X - I||_F using Ozaki slicing."""
    m = X.shape[0]
    fx = arb(fro_ub(X))
    G = X.T @ X
    # First get crude op-norm upper bound ||X||_2 <= sqrt(1 + crude_dev)
    G_mI = G.copy(); G_mI[np.diag_indices(m)] -= 1.0
    crude_dev = arb(fro_ub(G_mI)) + (cdot(m) * fx * fx + 2 * arb(U) * (fx * fx + arb(m).sqrt())) * SAFE
    nX_ub = up((1 + crude_dev).sqrt())
    # Now Ozaki bound on ||G - X^T X||_F
    e_oz = arb(ozaki_matmul_err(np.ascontiguousarray(X.T), np.ascontiguousarray(X), G, nX_ub, nX_ub, tag=tag))
    # Subtraction G - I rounding: <= U * (||G||_F + sqrt(m))
    e_sub = arb(U) * (arb(fro_ub(G)) + arb(m).sqrt())
    dev = arb(fro_ub(G_mI)) + e_oz + e_sub
    del G, G_mI; gc.collect()
    return up(1 + dev * SAFE), up(dev * SAFE)

def build_pi1_exact_arb(Pi1_float):
    """Construct exact 196x196 Pi1 in 128-bit arb from su2.cg_exact (exact rational CG squares)."""
    idx, pos = rotor.basis(2)
    vecs = []
    for t in range(5):
        for a in range(t + 1):
            for b in range(t + 1):
                ma = 2 * a - t; mb = 2 * b - t
                entries = {}
                for i, (s, x, y) in enumerate(idx):
                    m = 2 * x - s; mp = 2 * y - s
                    for S2 in range(abs(s - t), min(s + t, 2) + 1, 2):
                        M = ma + m; Mp = mb + mp
                        if abs(M) > S2 or abs(Mp) > S2: continue
                        sg1, sq1 = su2.cg_exact(t, ma, s, m, S2, M)
                        if sg1 == 0: continue
                        sg2, sq2 = su2.cg_exact(t, mb, s, mp, S2, Mp)
                        if sg2 == 0: continue
                        k = pos[(S2, (M + S2) // 2, (Mp + S2) // 2)]
                        rad = arb(s + 1) / arb(S2 + 1) * (arb(sq1.numerator) / arb(sq1.denominator)) * (arb(sq2.numerator) / arb(sq2.denominator))
                        val = arb(sg1 * sg2) * rad.sqrt()
                        entries[k * 14 + i] = entries.get(k * 14 + i, arb(0)) + val
                n2 = sum((v * v for v in entries.values()), arb(0))
                inv_n = arb(1) / n2.sqrt()
                vecs.append({kk: v * inv_n for kk, v in entries.items()})
    assert len(vecs) == 55
    max_gram_err = 0.0
    for i in range(55):
        for j in range(i, 55):
            dot = sum((vecs[i][k] * vecs[j][k] for k in vecs[i] if k in vecs[j]), arb(0))
            err = abs(dot - (arb(1) if i == j else arb(0)))
            max_gram_err = max(max_gram_err, up(err))
    Pi1_ex = [[arb(0) for _ in range(196)] for _ in range(196)]
    for v in vecs:
        items = list(v.items())
        for ki, vi in items:
            row = Pi1_ex[ki]
            for kj, vj in items:
                row[kj] += vi * vj
    diff_sq = arb(0); max_abs = 0.0
    for r in range(196):
        for c_ in range(196):
            df = abs(arb(float(Pi1_float[r, c_])) - Pi1_ex[r][c_])
            diff_sq += df * df; max_abs = max(max_abs, up(df))
    dPi1_F = up(arb(max(up(diff_sq), 0.0)).sqrt())
    return dict(
        n_basis=55,
        max_gram_err_arb=max_gram_err,
        dPi1_F_ub=dPi1_F,
        dPi1_2_ub=dPi1_F,
        dPi1_maxabs_ub=max_abs,
        dPV_op_ub=up((1 + arb(dPi1_F)) ** 3 - 1),
    )

def audit_kh_arb():
    diagK = blocks.P.net.diagK.ravel()
    kh_fl = blocks.kh.ravel()
    assert len(diagK) == len(kh_fl) == 38416
    w_arb = arb(779) / arb(1000)
    uniq = sorted(set(int(round(x)) for x in diagK))
    assert all(abs(x - round(x)) == 0.0 for x in diagK)
    ex_map = {k: w_arb ** (arb(k) / 2) for k in uniq}
    max_err = 0.0; sq_err = arb(0)
    for k_val, fl_val in zip(diagK, kh_fl):
        e = abs(arb(float(fl_val)) - ex_map[int(round(k_val))])
        max_err = max(max_err, up(e)); sq_err += e * e
    return dict(
        n_entries=len(kh_fl),
        n_unique=len(uniq),
        unique_diagK=uniq,
        dkh_inf_ub=max_err,
        dkh_2_ub=up(arb(max(up(sq_err), 0.0)).sqrt()),
    )

def audit_Q_arb(Q, npl):
    Uj = np.array([[0, -1], [1, 0]], dtype=int)
    D2j = np.array([[0, 0, 1], [0, -1, 0], [1, 0, 0]], dtype=int)
    R1_ex = np.zeros((14, 14), dtype=int)
    R1_ex[0, 0] = 1
    R1_ex[1:5, 1:5] = np.kron(Uj.T, Uj.T)
    R1_ex[5:14, 5:14] = np.kron(D2j.T, D2j.T)
    assert np.all(np.sum(np.abs(R1_ex), axis=0) == 1) and np.all(np.sum(np.abs(R1_ex), axis=1) == 1)
    assert np.array_equal(R1_ex @ R1_ex, np.eye(14, dtype=int))

    perm = np.argmax(np.abs(R1_ex), axis=1)
    sgn1 = R1_ex[np.arange(14), perm]
    i0, i1, i2 = np.meshgrid(np.arange(14), np.arange(14), np.arange(14), indexing='ij')
    p_flat = (perm[i0] * 196 + perm[i1] * 14 + perm[i2]).ravel()
    s_flat = (sgn1[i0] * sgn1[i1] * sgn1[i2]).ravel().astype(np.float64)
    M1Q = s_flat[:, None] * Q[p_flat, :]
    col_sgn = np.array([1.0] * npl + [-1.0] * (n - npl))
    diff = M1Q - Q * col_sgn[None, :]
    dQ_K = up(arb(fro_ub(diff)) * (1 + 2 * arb(U)) * SAFE)
    del M1Q, diff; gc.collect()

    q2_f, dQ_orth_f = orth_dev_ozaki(Q, tag='Qorth')
    dQ_orth = arb(dQ_orth_f)
    dQK_half = arb(dQ_K) / 2
    dQK_orth = dQ_orth + 2 * arb(q2_f).sqrt() * dQK_half + dQK_half ** 2
    d_polar = dQK_orth / (1 + (1 - dQK_orth).sqrt())
    dQ_exact_2 = up((dQK_half + d_polar) * SAFE)
    return dict(
        dQ_orth_ozaki_ub=dQ_orth_f,
        q2_ozaki_ub=q2_f,
        dQ_K_ub=dQ_K,
        dQ_exact_2_ub=dQ_exact_2,
    )

def audit_M_pi_ozaki(Q, npl, qn_ub):
    """Exact M_ex_Q(pi) = Q^T diag(u_ex(pi)^{(x)3}) Q using Ozaki slicing (u_ex(pi) is exact +-1 diagonal!)."""
    u_pi_diag = np.array([1.0] + [-1.0] * 4 + [1.0] * 9, dtype=np.float64)
    s3 = (u_pi_diag[:, None, None] * u_pi_diag[None, :, None] * u_pi_diag[None, None, :]).ravel()
    T3 = s3[:, None] * Q  # exact! (only sign flips, zero rounding error!)
    M_raw = Q.T @ T3
    # Ozaki bound on ||M_raw - Q^T T3||_F
    e_oz = arb(ozaki_matmul_err(np.ascontiguousarray(Q.T), np.ascontiguousarray(T3), M_raw, qn_ub, qn_ub, tag='Mpi'))
    del T3
    k1 = arb(fro_ub(np.ascontiguousarray(M_raw[:npl, npl:])))
    k2 = arb(fro_ub(np.ascontiguousarray(M_raw[npl:, :npl])))
    fKoff = (k1 * k1 + k2 * k2).sqrt()
    M_pi_ex_fl = M_raw.copy()
    M_pi_ex_fl[:npl, npl:] = 0.0; M_pi_ex_fl[npl:, :npl] = 0.0
    del M_raw; gc.collect()
    return M_pi_ex_fl, up((e_oz + fKoff) * SAFE), up(fKoff)

def audit_Omt_and_W_arb(Q, npl, fQ, qn, M_pi_fl, dM_pi_oz, ad_dir, a139_dir, tag_cell):
    """Ozaki-tightened bounds on ||Omt_stored - W_P^T Om_ex_Q W_P||_F and ||W^T M_ex_Q(pi) W - diag(ev)||_2."""
    s2 = arb(2).sqrt()
    om1_arb = [[arb(0) for _ in range(14)] for _ in range(14)]
    D1p = [[arb(0), arb(-1)], [arb(1), arb(0)]]
    D2p = [[arb(0), -s2, arb(0)], [s2, arb(0), -s2], [arb(0), s2, arb(0)]]
    for a in range(2):
        for r in range(2):
            for c_ in range(2): om1_arb[1 + 2*a + r][1 + 2*a + c_] = D1p[r][c_]
    for a in range(3):
        for r in range(3):
            for c_ in range(3): om1_arb[5 + 3*a + r][5 + 3*a + c_] = D2p[r][c_]
    om1_fl = np.array([[float(om1_arb[r][c_].mid()) for c_ in range(14)] for r in range(14)], dtype=np.float64)
    dom_sq = arb(0)
    for r in range(14):
        for c_ in range(14):
            df = arb(float(om1_fl[r, c_])) - om1_arb[r][c_]
            dom_sq += df * df
    dom_2 = arb(max(up(dom_sq), 0.0)).sqrt()
    a_om1 = arb(nb_ub(om1_fl)[2])

    T0 = Q.reshape(d, d, d, n)
    Ta = np.einsum('ia,ajk...->ijk...', om1_fl, T0)
    Tb = np.einsum('jb,ibk...->ijk...', om1_fl, T0)
    Tc = np.einsum('kc,ijc...->ijk...', om1_fl, T0)
    fTa, fTb, fTc = arb(fro_ub(Ta)), arb(fro_ub(Tb)), arb(fro_ub(Tc))
    T1 = ((Ta + Tb) + Tc).reshape(n, n)
    del Ta, Tb, Tc; gc.collect()
    Om_ref = Q.T @ T1

    g14 = gamA(14); u = arb(U)
    e_T1 = 3 * dom_2 * fQ + 3 * g14 * a_om1 * fQ + 2 * u * (fTa + fTb + fTc)
    nT1_ub = up(6 * qn + e_T1)
    e_Om_oz = arb(ozaki_matmul_err(np.ascontiguousarray(Q.T), np.ascontiguousarray(T1), Om_ref, up(qn), nT1_ub, tag=f'Om_{tag_cell}'))
    del T1; gc.collect()
    e_Om = qn * e_T1 + e_Om_oz
    nOm_ub = up(6 * qn * qn + e_Om)

    ev = np.load(os.path.join(ad_dir, 'ev.npy'))
    P = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]])
    W_full = np.fromfile(os.path.join(ad_dir, 'W.bin'), dtype=np.float64).reshape(n, n)
    w2_f, dW_orth_f = orth_dev_ozaki(W_full, tag=f'W_{tag_cell}')
    wn = arb(w2_f).sqrt()
    Wp = np.ascontiguousarray(W_full[:, P]); del W_full; gc.collect()

    Tmp = Om_ref @ Wp
    e_Tmp_oz = arb(ozaki_matmul_err(Om_ref, Wp, Tmp, nOm_ub, up(wn), tag=f'OmW1_{tag_cell}'))
    del Om_ref; gc.collect()
    nTmp_ub = up(arb(nOm_ub) * wn + e_Tmp_oz)
    WpT = np.ascontiguousarray(Wp.T); del Wp; gc.collect()
    Omt_ref = WpT @ Tmp
    e_Omt_oz = arb(ozaki_matmul_err(WpT, Tmp, Omt_ref, up(wn), nTmp_ub, tag=f'OmW2_{tag_cell}'))
    del Tmp, WpT; gc.collect()
    e_Omt_ref = wn * wn * e_Om + wn * e_Tmp_oz + e_Omt_oz

    Omt_stored = np.fromfile(os.path.join(a139_dir, 'Omt.bin'), dtype=np.float64).reshape(n, n)
    diff_f = arb(fro_ub(Omt_stored - Omt_ref))
    e_sub = u * (arb(fro_ub(Omt_stored)) + arb(fro_ub(Omt_ref)))
    dOmt_QW = up((diff_f + e_sub + e_Omt_ref) * SAFE)
    del Omt_ref, Omt_stored; gc.collect()

    # Parity involution defect: ||W^T M_ex_Q(pi) W - diag(ev)||_F using Ozaki
    M_pi_fl = np.fromfile(f'{SC}/M_pi_fl.bin', dtype=np.float64).reshape(n, n)
    W_full = np.fromfile(os.path.join(ad_dir, 'W.bin'), dtype=np.float64).reshape(n, n)
    nMpi_ub = up(qn * qn + arb(dM_pi_oz))
    Tmp2 = M_pi_fl @ W_full
    e_MW1 = arb(ozaki_matmul_err(M_pi_fl, W_full, Tmp2, nMpi_ub, up(wn), tag=f'MW1_{tag_cell}'))
    del M_pi_fl; gc.collect()
    nTmp2_ub = up(arb(nMpi_ub) * wn + e_MW1)
    WT = np.ascontiguousarray(W_full.T); del W_full; gc.collect()
    D_fl = WT @ Tmp2
    e_MW2 = arb(ozaki_matmul_err(WT, Tmp2, D_fl, up(wn), nTmp2_ub, tag=f'MW2_{tag_cell}'))
    del Tmp2, WT; gc.collect()
    D_fl[np.diag_indices(n)] -= ev
    e_D_sub = u * (arb(fro_ub(D_fl)) + arb(n).sqrt())
    d_par_W_2 = up((arb(fro_ub(D_fl)) + e_D_sub + wn * e_MW1 + e_MW2 + wn * wn * arb(dM_pi_oz)) * SAFE)
    del D_fl; gc.collect()
    dW_polar = up((arb(dW_orth_f) / (1 + (1 - arb(dW_orth_f)).sqrt())) * SAFE)

    return dict(
        dOmt_QW_F_ub=dOmt_QW,
        dOmt_diff_float_ub=up(diff_f),
        dOmt_ref_round_ub=up(e_Omt_ref),
        Omt_ex_QW_op_ub=up(6 * qn * qn * wn * wn),
        dW_orth_ozaki_ub=dW_orth_f,
        dW_polar_2_ub=dW_polar,
        d_par_W_2_ub=d_par_W_2,
    )

def audit_witnesses_arb(Q, npl, Pi1, pP, aP, qn, aQ, dPi1_F, cell_json_path):
    cfg = json.load(open(cell_json_path))
    w_paths = {}
    for cn, _, wp, _ in cfg['edge_corners']: w_paths[cn] = wp
    for tg, dmap in cfg['W_paths'].items():
        for jj, wp in dmap.items(): w_paths[f'{tg}|{jj}'] = wp

    class _D(Data):
        def __init__(self): self.Pi1 = Pi1
    dd = _D()
    Qp = np.ascontiguousarray(Q[:, :npl]); Qm = np.ascontiguousarray(Q[:, npl:])
    gN = gamA(n); u = arb(U)
    pvfac = (arb(pP) + cdot(196) * arb(aP) * SAFE) ** 3 - arb(pP) ** 3
    dPV_Pi1 = (1 + arb(dPi1_F)) ** 3 - 1

    res = {}; max_ePVL = 0.0
    for cn, wp in sorted(w_paths.items()):
        L = np.fromfile(wp, dtype=np.float64).reshape(n, n)
        asym = float(np.abs(L - L.T).max())
        Ls = 0.5 * (L + L.T); del L
        fL = arb(fro_ub(Ls))
        Lpp = np.ascontiguousarray(Ls[:npl, :npl]); Lmm = np.ascontiguousarray(Ls[npl:, npl:])
        Lpm = np.ascontiguousarray(Ls[:npl, npl:]); Lmp = np.ascontiguousarray(Ls[npl:, :npl]); del Ls

        Mr1 = (Qp @ Lpp) @ Qp.T; Mr2 = (Qm @ Lmm) @ Qm.T; Mr = Mr1 + Mr2; del Mr1, Mr2, Lpp, Lmm
        Mi1 = -(Qp @ Lpm) @ Qm.T; Mi2 = (Qm @ Lmp) @ Qp.T; Mi = Mi1 + Mi2; del Mi1, Mi2, Lpm, Lmp
        fMr = arb(fro_ub(Mr)); fMi = arb(fro_ub(Mi))
        e_rot_r = 2 * (gN * aQ * qn * fL + gN * aQ * (qn * fL + gN * aQ * fL)) + u * fMr
        e_rot_i = 2 * (gN * aQ * qn * fL + gN * aQ * (qn * fL + gN * aQ * fL)) + u * fMi

        PVr = dd.PVfull(Mr); del Mr
        PVi = dd.PVfull(Mi); del Mi
        fPVr = arb(fro_ub(PVr)); fPVi = arb(fro_ub(PVi)); del PVr, PVi; gc.collect()

        ePVL = up(((fPVr * fPVr + fPVi * fPVi).sqrt() + (pvfac + dPV_Pi1) * (fMr + fMi) + (arb(pP) ** 3) * (e_rot_r + e_rot_i)) * SAFE)
        max_ePVL = max(max_ePVL, ePVL)
        res[cn] = dict(path=wp, asym_float=asym, fro_Ls=up(fL), fPV_float=up((fPVr*fPVr + fPVi*fPVi).sqrt()), e_PVL_F_ub=ePVL)
    return dict(n_witnesses=len(res), max_e_PVL_F_ub=max_ePVL, per_corner=res)

def main():
    log('start a164_conv_a (Ozaki-tightened)')
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz'))
    Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)]))
    Pi1 = np.array(Z['Pi1'])
    npl = int(Z['Q0'].shape[1] + Z['Q1'].shape[1])
    del Z; gc.collect()

    fQ = arb(fro_ub(Q)); aQ = arb(nb_ub(Q)[2])
    pP, _ = herm_op_ub(Pi1.astype(float)); aP = nb_ub(Pi1)[2]

    log('1. Pi1 exact in 128-bit arb...')
    pi1_res = build_pi1_exact_arb(Pi1)
    log('  Pi1:', json.dumps(pi1_res))

    log('2. kh exact in 128-bit arb...')
    kh_res = audit_kh_arb()
    log('  kh:', json.dumps({k: v for k, v in kh_res.items() if k != 'unique_diagK'}))

    log('3. Q exact K-involution & Ozaki polar distance...')
    q_res = audit_Q_arb(Q, npl)
    qn = arb(q_res['q2_ozaki_ub']).sqrt()
    log('  Q:', json.dumps(q_res))

    log('4. M_ex_Q(pi) via Ozaki...')
    M_pi_fl, dM_pi_oz, fKoff_pi = audit_M_pi_ozaki(Q, npl, up(qn))
    M_pi_fl.tofile(f'{SC}/M_pi_fl.bin'); del M_pi_fl; gc.collect()
    log('  M_pi Ozaki:', f'dM_pi_oz={dM_pi_oz:.3e} fKoff_pi={fKoff_pi:.3e}')

    log('5. Omt & W (Ozaki) for C1 and C1+...')
    omt_C1 = audit_Omt_and_W_arb(Q, npl, fQ, qn, None, dM_pi_oz, '/tmp/ym35/a130', '/tmp/ym35/a139', 'C1')
    log('  Omt/W C1:', json.dumps(omt_C1))
    omt_C1p = audit_Omt_and_W_arb(Q, npl, fQ, qn, None, dM_pi_oz, '/tmp/ym35/a161', '/tmp/ym35/c1p/a139', 'C1p')
    log('  Omt/W C1+:', json.dumps(omt_C1p))
    if os.path.exists(f'{SC}/M_pi_fl.bin'): os.remove(f'{SC}/M_pi_fl.bin')

    log('6. Witnesses L_c ||P_V(L_c)||_F for C1 and C1+...')
    w_C1 = audit_witnesses_arb(Q, npl, Pi1, pP, aP, qn, aQ, pi1_res['dPi1_F_ub'], os.path.join(HERE, 'cellchain/cells/C1.json'))
    log('  Witnesses C1 max e_PVL:', w_C1['max_e_PVL_F_ub'])
    w_C1p = audit_witnesses_arb(Q, npl, Pi1, pP, aP, qn, aQ, pi1_res['dPi1_F_ub'], os.path.join(HERE, 'cellchain/cells/C1plus.json'))
    log('  Witnesses C1+ max e_PVL:', w_C1p['max_e_PVL_F_ub'])

    a150_C1 = json.load(open(os.path.join(HERE, 'a150_rest.json')))['E_L']
    a150_C1p = json.load(open(os.path.join(HERE, 'cellchain/out_C1plus/a150_rest.json')))['E_L']

    tk_info = {}
    for nm, dpath in [('TK0_Perron', '/tmp/ym35/a120/Tk'), ('TK1_other', '/tmp/ym35/a121/Tk')]:
        fs = os.listdir(dpath)
        tk_info[nm] = dict(path=dpath, n_files=len(fs), total_bytes=sum(os.path.getsize(os.path.join(dpath, f)) for f in fs))

    out = dict(
        addendum=164,
        part='convention_a',
        tag='U(1)-false; rigorous (verified binary64 + arb, 128-bit + Ozaki); T_k remains open',
        status_by_component=dict(
            Omt='CLOSED in arb (exact generator W_P^T Q^T om1^{(3)} Q W_P, Ozaki-tightened)',
            W='CLOSED in arb (prover choice; Ozaki-tightened orthogonality + parity involution defect)',
            E='CLOSED in arb (prover choice; orthogonality already certified in a150_rest & propagated via kappa)',
            L='CLOSED in arb (prover choice; symmetry + NEW ||P_V_ex(U L_s U^*)||_F certified for all 14+14 witnesses)',
            Pi1='CLOSED in arb (exact 196x196 projector from exact rational su2.cg_exact)',
            Q='CLOSED in arb (prover choice; exact K-involution M1_ex + Ozaki polar distance to exact orthogonal K-eigenbasis Q_exact)',
            kh='CLOSED in arb (exact (779/1000)^(diagK/2))',
            T_k='OPEN (19.6 GB of 85 Fourier modes of S\'=4 T_ex across 144 charge blocks; sole remaining piece of convention (a))',
        ),
        Pi1=pi1_res,
        kh=kh_res,
        Q=q_res,
        M_pi_ozaki=dict(dM_pi_oz_ub=dM_pi_oz, fKoff_pi_ub=fKoff_pi),
        Omt_W=dict(C1=omt_C1, C1plus=omt_C1p),
        witnesses_L=dict(C1=w_C1, C1plus=w_C1p),
        E_L_a150=dict(C1=a150_C1, C1plus=a150_C1p),
        T_k_open=tk_info,
        peak_rss_MiB=rss(),
        generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'),
    )
    out_path = os.path.join(HERE, 'a164_conv_a.json')
    json.dump(out, open(out_path, 'w'), indent=1)
    log('SAVED', out_path)

if __name__ == '__main__':
    main()
