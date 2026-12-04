"""Fixed-ψ (link S0 at q(ψ), 3 free links) moment SDP by ADMM in the FULL 2744 space (no U(1) blocks for ψ>0), complex64 storage to fit 1 GiB,
warm-started from a dual S (ψ=0 block dual or a previous ψ checkpoint).  NUMERIC search only; the certificate is checked afterwards in float64 by
psi_check (λ_min(S + P_V(G(ψ) - S)) with Weyl allowance; rigorous*).  Usage: psi_admm2.py tag psi cpu_budget warm_ckpt [every]
v2: tracks the BEST dual by a float32 λ_min(S + P_V(C - S)) estimate (warm start included, every `every` iterations) and saves/certifies that one,
since raw ADMM iterates are not monotone in the certificate (ψ=0.1875 failure)."""
import numpy as np, sys, os, json, time
import scipy.linalg as SL
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
tag, ps, budget = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]); warm = sys.argv[4]; EVERY = int(sys.argv[5]) if len(sys.argv) > 5 else 4
sys.argv = [sys.argv[0], 'noop4', tag]
import k3admm as A
from famsdp import Kern, mode_tensor, phis_q
from elimk import single_Y
st = A.structure(); boff = A.layout(st); n = st['n']; d = A.D(tag); c = float(np.load(os.path.join(d, 'lin.npz'))['c']); S0 = int(np.load(os.path.join(d, 'X.npz'))['S0'])
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]).astype(complex); Bm /= np.linalg.norm(Bm, axis=1)[:, None]; Pi1 = (Bm.T @ Bm.conj()).astype(np.complex64)
def to_T(Am): return np.ascontiguousarray(Am.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
def from_T(T): return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def PVt(T):
    T = Pi1 @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T
    return np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)
def PV(Am): return from_T(PVt(to_T(Am)))
cfile = os.path.join(d, f'psi_C_{ps}.npy')
if not os.path.exists(cfile):                       # build C in a child process so Kern's address space never coexists with the ADMM arrays
    import subprocess
    code = f"""
import numpy as np, sys; sys.path.insert(0, {H!r})
from famsdp import Kern, mode_tensor, phis_q
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2; del K
X = np.tensordot(W, phis_q(np.array([np.sin({ps}), 0, np.cos({ps}), 0]))[0], axes=([{S0}], [0])).reshape({n}, -1); del W
sigc = np.where(sig > 0, {c}, sig); C = (X * sigc) @ X.conj().T; C = 0.5 * (C + C.conj().T); C[np.diag_indices({n})] -= tail / {n}
np.save({cfile!r}, C)
"""
    subprocess.run([sys.executable, '-P', '-c', code], check=True)
C = np.load(cfile).astype(np.complex64); A.res('C')
ck = os.path.join(d, f'psi_admm_{ps}.npz')
if True:
    src = warm or os.path.join(d, 'admm_ckpt.npz'); w = np.load(src)
    if 'Yfull' in w.files or w['Y'].ndim == 2: Y = w['Y'].astype(np.complex64); U = w['U'].astype(np.complex64); rho = float(w['rho'])
    else:
        rho = float(w['rho']); Y = np.zeros((n, n), np.complex64); U = np.zeros((n, n), np.complex64)
        for b, I in enumerate(st['blocks']):
            Y[np.ix_(I, I)] = w['Y'][boff[b]:boff[b + 1]].reshape(len(I), len(I)); U[np.ix_(I, I)] = w['U'][boff[b]:boff[b + 1]].reshape(len(I), len(I))
    it = 0
    del w
nC = float(np.linalg.norm(C)); ALPHA = 1.6; t0 = time.process_time(); log = []
def est():
    S = -rho * U; S = 0.5 * (S + S.conj().T); F = PV(C - S); F += S; del S; F = 0.5 * (F + F.conj().T)
    return float(SL.eigh(F, eigvals_only=True, subset_by_index=[0, 0], driver='evr', overwrite_a=True, check_finite=False)[0])
best = est(); bit = it; np.savez(ck + '.tmp.npz', Y=Y, U=U, rho=rho, it=it); os.replace(ck + '.tmp.npz', ck); print('warm est', best, flush=True)
while time.process_time() - t0 < budget:
    Z = Y - U - C / rho; Pz = PV(Z); del Z
    Pz[np.diag_indices(n)] += (n - float(np.real(np.trace(Pz)))) / n                    # Π_A (I ∈ V_full)
    Xh = ALPHA * Pz + (1 - ALPHA) * Y; rp = float(np.linalg.norm(Pz - Y)); del Pz
    Wm = Xh + U; del Xh; Wm = 0.5 * (Wm + Wm.conj().T); ev, Q = SL.eigh(Wm.copy(), driver="evr", overwrite_a=True, check_finite=False); Yn = (Q * np.maximum(ev, 0)) @ Q.conj().T; del Q
    U = Wm - Yn; rd = float(rho * np.linalg.norm(Yn - Y)); Y = Yn; del Wm, Yn; it += 1
    if it % 5 == 0:
        info = dict(it=it, rp=rp, rd=rd, obj_mu=float(np.real(np.vdot(C, Y))) / n, cpu=time.process_time() - t0); log.append(info); print(info, flush=True)
    if it % EVERY == 0:
        e = est(); print('it', it, 'est', e, 'best', best, flush=True)
        if e > best: best = e; bit = it; np.savez(ck + '.tmp.npz', Y=Y, U=U, rho=rho, it=it); os.replace(ck + '.tmp.npz', ck)
A.res('admm'); del Y, U; w = np.load(ck); U = w['U']; Y = None; print('best est', best, 'at it', bit, flush=True)
# float64 certificate check with S = -rho U
S = (-rho * U).astype(complex); S = 0.5 * (S + S.conj().T); del U
del C; Cd = np.load(cfile)
Pi1 = Pi1.astype(complex)
Dm = Cd - S; del Cd; E = PV(Dm); del Dm; rv = float(np.linalg.norm(PV(E) - E)); F = S + E; del E, S
F = 0.5 * (F + F.conj().T); ev = SL.eigh(F, eigvals_only=True, driver="evr", overwrite_a=True, check_finite=False); del F
er = float(10 * n * np.finfo(float).eps * np.abs(ev).max()); gl = n * (float(ev[0]) - er - rv)
out = dict(tag=tag, psi=ps, c=c, S0=S0, it=it, best_it=bit, best_est32=best, warm=warm, lmin=float(ev[0]), eig_err=er, resid=rv, g_lower=gl, certified=bool(gl > 0), log=log)
json.dump(out, open(os.path.join(d, f'psi_admm_{ps}.json'), 'w'), indent=1); print({k: v for k, v in out.items() if k != 'log'}, flush=True); A.res('check')
