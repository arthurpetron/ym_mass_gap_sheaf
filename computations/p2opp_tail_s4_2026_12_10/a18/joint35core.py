"""A35 joint multi-twist primal-dual ADMM core (store-agnostic; used by sanity35.py on 20x20 toys and joint35.py on n = 2744).
Problem (primal):  f_joint = max_{L_0..L_{p-1} in V_perp} min_j lmin(G_j + sum_m Phi[j,m] L_m).
Dual:  min sum_j Tr(Y_j G_j)  s.t.  Y_j >= 0,  sum_j Tr Y_j = 1,  (I - P_V)(sum_j Phi[j,m] Y_j) = 0  (m = 0..p-1).
Weak duality (I in V, so delta I shifts keep the dual feasible): for every L_m in V_perp and feasible Y,
  min_j lmin(G_j + L(t_j)) <= sum_j Tr(Y_j (G_j + L(t_j))) = sum_j Tr(Y_j G_j)    (since sum_j Phi[j,m] Y_j in V, L_m in V_perp).
Scaled ADMM (split Y = Z, Z_j >= 0, over-relaxation alpha):
  W_j = Z_j - U_j - G_j/rho;  Y = Pi_aff(W):  R_m = sum_j Phi[j,m] W_j,  X = (Phi^T Phi)^{-1} (I-P_V)R  (only p calls to P_V),
  Y_j = W_j - sum_m Phi[j,m] X_m - tau I,  tau = (sum_j Tr W_j - 1)/(J n)   [Tr((I-P_V)X) = 0 since I in V];
  Yh = alpha Y + (1-alpha) Z;  Z = Pi_psd(Yh + U);  U = Yh + U - Z  (U <= 0).
Primal multipliers (least-squares extraction; ANY L_m in V_perp gives a valid lower bound):
  L = -(Phi^T Phi)^{-1} Phi^T [(I-P_V)(G_j + rho U_j)]_j ;  for J = p = 1 this is the A30 formula L_k = -(I-P_V)(G + rho U)."""
import numpy as np, scipy.linalg as sl, time, json

def lmin(A):
    return float(sl.eigh(A, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])

def psd_split(W):
    e, Qv = sl.eigh(W, overwrite_a=True, check_finite=False, driver='evd')
    T = Qv * np.maximum(e, 0); Zn = T @ Qv.T; T = Qv * np.minimum(e, 0); Un = T @ Qv.T; del T, Qv
    return 0.5 * (Zn + Zn.T), 0.5 * (Un + Un.T)

class Joint:
    def __init__(self, st, PV, Phi, n, alpha=1.7, log=print):
        self.st, self.PV, self.Phi, self.n, self.alpha, self.log = st, PV, np.asarray(Phi, float), n, alpha, log
        self.J, self.p = self.Phi.shape; self.Ginv = np.linalg.inv(self.Phi.T @ self.Phi)
        self.trG = [float(np.trace(st.get(f'G{j}'))) for j in range(self.J)]
    def Qp(self, X):
        P = self.PV(X); X = X - P; del P; return 0.5 * (X + X.T)
    def combine(self, names, coef):          # sum_k coef[k] * st[names[k]]
        out = None
        for nm, c in zip(names, coef):
            if c == 0: continue
            A = self.st.get(nm)
            if out is None: out = c * A
            else: out += c * A
            del A
        return out if out is not None else np.zeros((self.n, self.n))
    def init(self, Lfit, rho, beta=1e-6, k=64):
        """Lfit: list of p matrices (already in V_perp) -> Z_j Gibbs states (trace 1/J), U_j = -(G_j + L(t_j) - lmin I)/rho."""
        for m in range(self.p): self.st.put(f'L{m}', Lfit[m])
        mins = []
        for j in range(self.J):
            S = self.st.get(f'G{j}') + self.combine([f'L{m}' for m in range(self.p)], self.Phi[j])
            kk = min(k, self.n); ev, V = sl.eigh(S, subset_by_index=[0, kk - 1], driver='evr', check_finite=False)
            wt = np.exp(-(ev - ev[0]) / beta); wt /= wt.sum() * self.J; Z = (V * wt) @ V.T; del V
            S[np.diag_indices(self.n)] -= ev[0]; self.st.put(f'Z{j}', 0.5 * (Z + Z.T)); self.st.put(f'U{j}', -S / rho); mins.append(float(ev[0])); del S, Z
        self.rho = rho; return mins
    def W(self, j):
        W = self.st.get(f'Z{j}'); W -= self.st.get(f'U{j}'); W -= self.st.get(f'G{j}') / self.rho; return W
    def step(self, check=False):
        J, p, n = self.J, self.p, self.n; trW = 0.0
        for m in range(p):                       # R_m streamed (one accumulator at a time)
            R = None
            for j in range(J):
                W = self.W(j)
                if m == 0: trW += float(np.trace(W))
                R = self.Phi[j, m] * W if R is None else R + self.Phi[j, m] * W; del W
            self.st.put(f'QR{m}', self.Qp(R)); del R
        tau = (trW - 1.0) / (J * n); PG = self.Phi @ self.Ginv; rp2 = rd2 = 0.0; stats = []
        for j in range(J):
            Y = self.W(j); Y -= self.combine([f'QR{m}' for m in range(p)], PG[j]); Y[np.diag_indices(n)] -= tau
            if check:
                G = self.st.get(f'G{j}'); stats.append(dict(Y_lmin=lmin(Y), trYG=float(np.sum(Y * G)), trY=float(np.trace(Y)))); del G
                self.st.put(f'Ycur{j}', Y)
            Z = self.st.get(f'Z{j}'); U = self.st.get(f'U{j}')
            Yh = self.alpha * Y + (1 - self.alpha) * Z; Yh += U; del U
            Zn, Un = psd_split(Yh); del Yh
            rp2 += float(np.linalg.norm(Y - Zn)) ** 2; rd2 += float(np.linalg.norm(Zn - Z)) ** 2; del Y, Z
            self.st.put(f'Z{j}', Zn); self.st.put(f'U{j}', Un); del Zn, Un
        rp, rd = np.sqrt(rp2), self.rho * np.sqrt(rd2); out = dict(rp=rp, rd=rd, rho=self.rho)
        if check:
            dl = max(0.0, -min(s['Y_lmin'] for s in stats)) * (1 + 1e-9) + 1e-12; trY = sum(s['trY'] for s in stats)
            out.update(dual_b0=(sum(s['trYG'] for s in stats) + dl * sum(self.trG)) / (trY + J * n * dl), delta=dl, trY=trY, Y_lmins=[s['Y_lmin'] for s in stats])
        return out
    def primal(self, tag='Lcur'):
        J, p = self.J, self.p
        for m in range(p):
            A = None
            for j in range(J):
                B = self.st.get(f'G{j}'); B += self.rho * self.st.get(f'U{j}')
                A = self.Phi[j, m] * B if A is None else A + self.Phi[j, m] * B; del B
            self.st.put(f'QA{m}', self.Qp(A)); del A
        for m in range(p):
            L = -self.combine([f'QA{k}' for k in range(p)], self.Ginv[m]); self.st.put(f'{tag}{m}', 0.5 * (L + L.T)); del L
        lm = []
        for j in range(J):
            S = self.st.get(f'G{j}') + self.combine([f'{tag}{m}' for m in range(p)], self.Phi[j]); lm.append(lmin(S)); del S
        return min(lm), lm
    def balance(self):
        rp, rd = self._last
        if rp > 10 * rd: self.rescale(self.rho * 2)
        elif rd > 10 * rp: self.rescale(self.rho / 2)
    def rescale(self, rnew):
        for j in range(self.J):
            U = self.st.get(f'U{j}'); U *= self.rho / rnew; self.st.put(f'U{j}', U); del U
        self.rho = rnew
    def run(self, budget, every=5, rhomin=5e-4, rhomax=0.04, stop_p=1e-6, stop_d=-1e-6, keep_best=None):
        t0 = time.time(); it = 0; checks = []; best_p = best_d = None; stop = None
        while time.time() - t0 < budget:
            it += 1; chk = (it % every == 0 or it == 1); r = self.step(check=chk); self._last = (r['rp'], r['rd']); r['it'] = it; r['wall'] = time.time() - t0
            if chk:
                pl, pls = self.primal(); r.update(primal_lmin=pl, primal_by_twist=pls); checks.append(r); self.log(r)
                if best_p is None or pl > best_p['primal_lmin']:
                    best_p = r
                    for m in range(self.p): self.st.put(f'Lbest{m}', self.st.get(f'Lcur{m}'))
                if best_d is None or r['dual_b0'] < best_d['dual_b0']:
                    best_d = r
                    for j in range(self.J): self.st.put(f'Ybest{j}', self.st.get(f'Ycur{j}'))
                if pl > stop_p: stop = f'primal>{stop_p:g}'; break
                if r['dual_b0'] < stop_d: stop = f'dual<{stop_d:g}'; break
            if it % 5 == 0:
                self.balance(); rc = min(max(self.rho, rhomin), rhomax)
                if rc != self.rho: self.rescale(rc)
        return dict(iters=it, stop=stop, checks=checks, best_primal=best_p, best_dual=best_d, wall=time.time() - t0)
    def recheck(self, delta):
        """from-store re-check of best witnesses: L_m in V_perp, symmetry, full eigvalsh at every twist, ||L_m||_op; Yf = (Ybest + delta I)/Tr."""
        J, p, n = self.J, self.p, self.n; o = dict(L_PV_fro=[], L_sym=[], L_op=[], L_fro=[], lmin_full=[])
        for m in range(p):
            L = self.st.get(f'Lbest{m}'); o['L_PV_fro'].append(float(np.linalg.norm(self.PV(L)))); o['L_sym'].append(float(np.abs(L - L.T).max()))
            e = np.linalg.eigvalsh(L); o['L_op'].append(float(max(abs(e[0]), abs(e[-1])))); o['L_fro'].append(float(np.linalg.norm(L))); del L, e
        for j in range(J):
            S = self.st.get(f'G{j}') + self.combine([f'Lbest{m}' for m in range(p)], self.Phi[j]); o['lmin_full'].append(float(np.linalg.eigvalsh(S)[0])); del S
        o['primal_full'] = min(o['lmin_full'])
        tr = sum(float(np.trace(self.st.get(f'Ybest{j}'))) for j in range(J)) + J * n * delta; num = 0.0; ylm = []
        for m in range(p):
            Acc = None
            for j in range(J):
                Y = self.st.get(f'Ybest{j}'); Y[np.diag_indices(n)] += delta; Y /= tr
                if m == 0:
                    ylm.append(float(np.linalg.eigvalsh(Y)[0])); num += float(np.sum(Y * self.st.get(f'G{j}')))
                Acc = self.Phi[j, m] * Y if Acc is None else Acc + self.Phi[j, m] * Y; del Y
            o.setdefault('Yf_Qres_fro', []).append(float(np.linalg.norm(Acc - self.PV(Acc)))); del Acc
        o.update(Yf_lmin=min(ylm), Yf_lmins=ylm, Yf_trace=1.0, dual_full=num); return o
