"""Low-rank exact-in-model kernel of the k-step block B = K M_{th_1} K ... M_{th_{k-1}} K (P2opp, PW s<=2), via dense charge blocks.
B = Kh C Kh, C = T_1 ... T_{k-1} (T = Kh M Kh, block diagonal in (Q_L,Q_R)).  Per block: SVD of Kh_b C_b Kh_b, keep
singular values >= CUT * s_0.  B(x,y) = sum s_k (Phi(x)^T U_k) (W_k^H conj Phi(y)) (+ dropped tail, bounded by
s_cut * |Kh Phi|^2-type estimate).  NUMERIC (float)."""
import numpy as np, sys, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from blocks import *
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FP
# Model flag (env P2OPP_MODEL): 't' (default) = code model, product of per-plaquette compressions (unchanged path);
# 'ex' = corrected model T_ex = K^1/2 Herm(P f01 Pi f12 Pi f23 Pi f_tw P) K^1/2, intermediate cutoff S'=4, charge blocks precomputed by
# computations/p2opp_gap_transfer_2026_12_05/texb.py (texb_SP4.bin, row 1; centre twist only).  Static (single-theta) kernels only.
import os
MODEL = os.environ.get('P2OPP_MODEL', 't'); assert MODEL in ('t', 'ex'), MODEL
EXDIR = '/workspace/backchain_wt/computations/p2opp_gap_transfer_2026_12_05'
def ex_block(key, th):
    assert abs(th[0] - np.pi / 2) < 1e-15 and abs(th[1] - np.pi / 2) < 1e-15, 'ex model: centre twist only'
    off = np.load(os.path.join(EXDIR, 'texb_SP4_off.npy')); tot = int(off[-1]); b = keys.index(key); m = len(BLK[key])
    with open(os.path.join(EXDIR, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
class Kern:
    def __init__(self, ths, cut=1e-9, keep_T=False):
        t = time.time(); As = {}
        for th in set(ths): As[th] = pair_mats(th)
        self.modes = []; self.allsv = []; self.Tspec = {}
        order = [(0, 0)] + [k for k in BLK if k != (0, 0)]; self.s0 = None
        for key in order:
            I = BLK[key]; C = None
            if len(set(ths)) == 1:          # static: eigen-decomposition of T_b, B = Kh V L^k V^H Kh
                lam, V = np.linalg.eigh(Tblock(As[ths[0]], I) if MODEL == 't' else ex_block(key, ths[0])); s = lam ** len(ths); o = np.argsort(-np.abs(s)); s = s[o]; V = V[:, o]
                U = kh[I][:, None] * V; self.allsv.append((key, np.abs(s))); self.Tspec[key] = lam
                if self.s0 is None: self.s0 = s[0]
                keep = np.abs(s) >= cut * self.s0
                if keep.any(): self.modes.append((key, I, U[:, keep].copy(), s[keep], U[:, keep].copy()))
                continue
            assert MODEL == 't', 'ex model: static kernels only'
            for th in ths:
                Tb = Tblock(As[th], I)
                if keep_T and len(set(ths)) == 1 and C is None: self.Tspec[key] = np.linalg.eigvalsh(Tb)
                C = Tb if C is None else C @ Tb
            G = kh[I][:, None] * C * kh[I][None, :]
            U, s, Wh = np.linalg.svd(G)
            self.allsv.append((key, s))
            if self.s0 is None: self.s0 = s[0]
            keep = s >= cut * self.s0
            if keep.any(): self.modes.append((key, I, U[:, keep].copy(), s[keep], Wh.conj().T[:, keep].copy()))
            del U, Wh, G, C
        s0 = self.s0; assert s0 == max(np.abs(s).max() for _, s in self.allsv), 'Perron block not (0,0)'
        self.NORM2 = float(sum((s_ + 1) ** 2 * P.net.w ** P.net.c[P.net.idx.index((s_, 0, 0))] for s_ in range(3)) ** 4) if len(set(ths)) == 1 else 38416.
        self.cut = cut; self.secs = time.time() - t
        self.k0 = [m for m in self.modes if m[3][0] == s0][0]
        self.nmodes = sum(len(m[3]) for m in self.modes)
    def phis(self, Q):
        Q = np.asarray(Q).reshape(-1, 4, 4); Q = Q / np.linalg.norm(Q, axis=2)[:, :, None]
        return [FP.phis(Q[:, i]) for i in range(4)]
    def h(self, Q):
        Q = np.asarray(Q).reshape(-1, 16)
        if len(Q) > 1000:
            parts = [self.h(Q[i:i + 1000]) for i in range(0, len(Q), 1000)]
            return tuple(np.concatenate([p[j] for p in parts]) for j in range(3))
        return self._h(Q)
    def _h(self, Q):
        """one-point CS function h(x) = sum_{k>=1} |s_k/s_0| |u_k(x)|^2/|u_0(x)|^2 (kept modes) and the tail bound
        cut*NORM2/|u_0|^2, NORM2 = sum over ALL modes |u_k(x)|^2 (= |Kh Phi|^2 = 285.6 for eig mode; |Phi|^2 = 38416 for svd mode)."""
        ph = self.phis(Q); acc = 0; u0 = None
        for k, I, U, s, W in self.modes:
            a = self.Phi_b(ph, I) @ U
            if s[0] == self.s0: u0 = a[:, 0]; a = a[:, 1:]; ss = s[1:]
            else: ss = s
            acc = acc + (np.abs(a) ** 2) @ (np.abs(ss) / self.s0)
        u2 = np.abs(u0) ** 2
        return acc / u2, self.cut * self.NORM2 / u2, u2
    def Phi_b(self, ph, I):
        return ph[0][:, IDX4[0, I]] * ph[1][:, IDX4[1, I]] * ph[2][:, IDX4[2, I]] * ph[3][:, IDX4[3, I]]
    def kernel(self, QX, QY, normalized=True, s0_only=False):
        px, py = self.phis(QX), self.phis(QY)
        Bm = 0; u0 = w0 = None
        for k, I, U, s, W in self.modes:
            fx = self.Phi_b(px, I); fy = self.Phi_b(py, I)
            a = fx @ U; b = fy.conj() @ W.conj()          # W_k^H conj Phi(y) = conj(Phi(y)^T... ) -> (conj fy) @ conj(W)
            Bm = Bm + (a * s) @ b.T
            if s[0] == self.s0: u0, w0 = a[:, 0], b[:, 0]
        if not normalized: return Bm
        if s0_only: return u0, w0
        return Bm / (self.s0 * u0[:, None] * w0[None, :]), u0, w0
def slice_pts(ng):
    ph = np.arange(ng) * 2 * np.pi / ng; A = np.array(np.meshgrid(ph, ph, ph, indexing='ij')).reshape(3, -1).T
    A = np.concatenate([np.zeros((len(A), 1)), A], 1); Q = np.zeros((len(A), 4, 4)); Q[:, :, 2] = np.cos(A); Q[:, :, 3] = np.sin(A)
    return Q
def logcr_max(L):
    best = -1; arg = None
    for i in range(L.shape[0]):
        dd = L[i][None, :] - L; v = dd.max(1) + (-dd).max(1); k = np.argmax(v)
        if v[k] > best: best = v[k]; arg = (i, k)
    return best, arg
if __name__ == '__main__':
    th = tuple(float(x) for x in sys.argv[1:3]) if len(sys.argv) > 2 else (np.pi / 2, np.pi / 2)
    K = Kern([th] * 7); print('kern', th, 'secs', K.secs, 'modes kept', K.nmodes, 'leading block', K.k0[0], flush=True)
    sv = sorted([(s[0] / K.s0, k) for k, s in K.allsv], reverse=True)[:8]; print('top block sv ratios', sv)
    # check vs KB.kernel on a few points
    pts = KB.points(6); Q = np.array(pts)
    Bk = KB.kernel([(th, None)] * 7, pts, pts); Bl = K.kernel(Q, Q, normalized=False)
    print('check vs KB.kernel: max rel err', np.abs(Bl - Bk).max() / np.abs(Bk).max(), 'imag', np.abs(Bl.imag).max())
    rng = np.random.default_rng(1)
    S = slice_pts(12); R = rng.normal(size=(600, 4, 4)); KBp = np.array(KB.points(60))
    Q = np.concatenate([S.reshape(-1, 4, 4), R, KBp]); Bt, u0, w0 = K.kernel(Q, Q)
    print('u0 phase spread', np.abs(np.angle(u0 * w0)).max(), 'imag Bt', np.abs(Bt.imag).max())
    Bt = Bt.real; print('Btilde max', Bt.max(), 'min', Bt.min(), '2log(max/min)', 2 * np.log(Bt.max() / Bt.min()), 'diag max', np.diag(Bt).max())
    L = np.log(Bt); D, arg = logcr_max(L); print('sampled 4-pt Delta', D, arg)
    res('end')
