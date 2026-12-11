"""A15 float exploration (NOT rigorous): quotient-sphere relaxation (Lemma Q). E[g^2|c] = int_{S^2} l4(theta)^2 cos^2 s k4(theta) rho |b2| dA / int k4 rho |b2| dA,
b = (cos th, sin th cos s, sin th sin s). Primal values for bump/ridge profiles rho in C2(kappa, G0) and for true 3-kernel circle averages."""
import numpy as np, json, sys
w = 0.779
def kser(x, S):
    U0 = np.ones_like(x); U1 = 2 * x; K = U0 + 2 * w ** 3 * U1; D0 = np.zeros_like(x); D1 = 2 * np.ones_like(x); Kx = 2 * w ** 3 * D1
    for s in range(2, S + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0; c = (s + 1) * w ** (s * (s + 2)); K = K + c * U2; Kx = Kx + c * D2; U0, U1, D0, D1 = U1, U2, D1, D2
    return K, Kx
KT = 4.99448; G0 = 9.9929
NT, NSg = 400, 400
th = (np.arange(NT) + .5) * np.pi / NT; s = (np.arange(NSg) + .5) * np.pi / NSg
T, Sg = np.meshgrid(th, s, indexing='ij')
B = np.stack([np.cos(T), np.sin(T) * np.cos(Sg), np.sin(T) * np.sin(Sg)], -1)
K4, K4x = kser(np.cos(th), 4); l = -np.sin(th) * K4x / K4
f = (l ** 2)[:, None] * np.cos(Sg) ** 2
wt = K4[:, None] * np.sin(T) * np.sin(Sg) * np.sin(T)   # k4 |b2| dA
def val(logrho):
    m = np.exp(logrho - logrho.max()) * wt; return np.sqrt((f * m).sum() / m.sum())
def bump(q, kx, ky=None):
    """log rho = -kx/2 d^2 (isotropic) capped to slope G0"""
    d = np.arccos(np.clip(B @ q, -1, 1)); d1 = G0 / kx
    return np.where(d < d1, -kx * d ** 2 / 2, -kx * d1 ** 2 / 2 - G0 * (d - d1))
res = {}
best = (0, None)
for al in np.linspace(1.6, np.pi, 40):
    for sb in (0.0, 0.3, 0.6, 1.0, np.pi / 2):
        q = np.array([np.cos(al), np.sin(al) * np.cos(sb), np.sin(al) * np.sin(sb)])
        v = val(bump(q, KT))
        if v > best[0]: best = (v, (al, sb))
res['iso_bump'] = dict(val=best[0], centre=best[1])
print('iso bump', best, flush=True)
# ridge along the X-meridian great circle (b2 = 0), Gaussian in distance to it, times radial factor about the pole
best = (0, None)
for kr in (KT, ):
    for al in np.linspace(1.8, np.pi, 30):
        for kt in (0, 1, 2, 3, 4, KT):
            dr = np.arcsin(np.clip(np.abs(B[..., 2]), 0, 1))   # distance to great circle b2=0
            q = np.array([np.cos(al), np.sin(al), 0.0]); d = np.arccos(np.clip(B @ q, -1, 1))
            lr = -kr * dr ** 2 / 2 - kt * d ** 2 / 2
            v = val(lr)
            if v > best[0]: best = (v, (kr, al, kt))
res['ridge'] = dict(val=best[0], par=best[1]); print('ridge', best, flush=True)
# true 3-kernel circle averages: centres along axis at angle al (A13 maximiser type)
def true_val(cs):
    # rho(b) = circle average over phi of Psi(b0, b1, b2 cos phi, b2 sin phi)
    NP = 64; ph = (np.arange(NP) + .5) * 2 * np.pi / NP; acc = 0
    for p in ph:
        U = np.stack([B[..., 0], B[..., 1], B[..., 2] * np.cos(p), B[..., 2] * np.sin(p)], -1)
        lw = sum(np.log(kser(np.clip(U @ c, -1, 1), S)[0]) for c, S in zip(cs, (4, 30, 30)))
        acc = acc + np.exp(lw)
    return val(np.log(acc / NP))
best = (0, None)
for al in np.linspace(2.0, 2.8, 17):
    c = np.array([np.cos(al), np.sin(al), 0, 0]); v = true_val([c, c, c])
    if v > best[0]: best = (v, al)
res['true_axis'] = dict(val=best[0], al=best[1]); print('true axis-aligned centres', best, flush=True)
json.dump(res, open('q2_primal_float.json', 'w'), indent=1)
