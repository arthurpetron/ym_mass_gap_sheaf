"""SU(2) building blocks, conventions fixed once (index i <-> m = -j + i, doubled ints J = 2j).
Exact Clebsch-Gordan via the Racah formula in Fractions (value = sign * sqrt(rational));
floats are derived from the exact value (relative error <= 2^-52)."""
from fractions import Fraction as Fr
from math import factorial as fa, isqrt
import functools, numpy as np

def _f(n2):  # factorial of a doubled-int that must be even
    assert n2 % 2 == 0 and n2 >= 0, n2
    return fa(n2 // 2)

@functools.lru_cache(maxsize=None)
def cg_exact(J1, M1, J2, M2, J, M):
    """<j1 m1 j2 m2 | j m> as (sign, square) with square a Fraction; doubled args."""
    if M1 + M2 != M or abs(M1) > J1 or abs(M2) > J2 or abs(M) > J: return (0, Fr(0))
    if (J1 + M1) % 2 or (J2 + M2) % 2 or (J + M) % 2: return (0, Fr(0))
    if J < abs(J1 - J2) or J > J1 + J2 or (J1 + J2 + J) % 2: return (0, Fr(0))
    pre = Fr((J + 1) * _f(J + J1 - J2) * _f(J - J1 + J2) * _f(J1 + J2 - J), _f(J1 + J2 + J + 2))
    pre *= _f(J + M) * _f(J - M) * _f(J1 - M1) * _f(J1 + M1) * _f(J2 - M2) * _f(J2 + M2)
    s = Fr(0)
    for k2 in range(0, J1 + J2 + 2, 2):
        args = [J1 + J2 - J - k2, J1 - M1 - k2, J2 + M2 - k2, J - J2 + M1 + k2, J - J1 - M2 + k2]
        if min(args) < 0: continue
        den = _f(k2) * np.prod([_f(a) for a in args], dtype=object)
        s += Fr((-1) ** (k2 // 2), int(den))
    if s == 0: return (0, Fr(0))
    return (1 if s > 0 else -1, pre * s * s)

def cg(J1, M1, J2, M2, J, M):
    sg, sq = cg_exact(J1, M1, J2, M2, J, M)
    return 0.0 if sg == 0 else sg * float(sq) ** 0.5

def ms(J): return list(range(-J, J + 1, 2))

@functools.lru_cache(maxsize=None)
def cg_tensor(J1, J2, J):
    """C[i1,i2,k] = <j1 m1 j2 m2 | j m>."""
    C = np.zeros((J1 + 1, J2 + 1, J + 1))
    for i1, m1 in enumerate(ms(J1)):
        for i2, m2 in enumerate(ms(J2)):
            M = m1 + m2
            if abs(M) <= J:
                C[i1, i2, (M + J) // 2] = cg(J1, m1, J2, m2, J, M)
    return C

@functools.lru_cache(maxsize=None)
def threej(J1, J2, J3):
    """normalised invariant of D^j1 x D^j2 x D^j3 (Wigner 3j), real."""
    T = np.zeros((J1 + 1, J2 + 1, J3 + 1))
    for i1, m1 in enumerate(ms(J1)):
        for i2, m2 in enumerate(ms(J2)):
            m3 = -m1 - m2
            if abs(m3) <= J3:
                ph = (-1) ** ((J1 - J2 - m3) // 2)
                T[i1, i2, (m3 + J3) // 2] = ph / (J3 + 1) ** 0.5 * cg(J1, m1, J2, m2, J3, -m3)
    return T

@functools.lru_cache(maxsize=None)
def eps(J):
    """conj(D^j(U)) = eps D^j(U) eps^T, eps real orthogonal (verified in tests)."""
    E = np.zeros((J + 1, J + 1))
    for i, m in enumerate(ms(J)):
        E[i, (-m + J) // 2] = (-1) ** ((J - m) // 2)
    return E

def spin_mats(J):
    m = np.array(ms(J)) / 2.0; j = J / 2.0; n = J + 1
    Jz = np.diag(m).astype(complex)
    Jp = np.zeros((n, n), complex)
    for i in range(n - 1):
        Jp[i + 1, i] = np.sqrt(j * (j + 1) - m[i] * (m[i] + 1))
    Jx = (Jp + Jp.conj().T) / 2; Jy = (Jp - Jp.conj().T) / 2j
    return Jx, Jy, Jz

def Dmat(J, q):
    """spin-j rep of the unit quaternion q (U = exp(-i theta n.sigma/2))."""
    q = np.asarray(q, float); w0 = np.clip(q[0], -1, 1); v = q[1:]
    th = 2 * np.arccos(w0); s = np.linalg.norm(v)
    if s < 1e-15: n = np.array([0, 0, 1.0])
    else: n = v / s
    Jx, Jy, Jz = spin_mats(J)
    H = n[0] * Jx + n[1] * Jy + n[2] * Jz
    ev, P = np.linalg.eigh(H)
    return (P * np.exp(-1j * th * ev)) @ P.conj().T

def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                     a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
def qinv(a): return np.array([a[0], -a[1], -a[2], -a[3]])
def qrand(rng):
    x = rng.normal(size=4); return x / np.linalg.norm(x)
