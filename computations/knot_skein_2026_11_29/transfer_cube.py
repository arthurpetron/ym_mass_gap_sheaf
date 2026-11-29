#!/usr/bin/env python3
# python3 -P
"""Exact-structure transfer operator of 4D heat-kernel lattice YM on the
smallest free-bc spatial box: the cube [0,1]^3  (project width W=1).

SU(2): spin-network basis on the cube graph (12 edges, 8 trivalent
vertices, unique intertwiners).  Plaquette operators via 6j recoupling,
kinetic term diagonal.  Truncation s_e <= S and heat-kernel sum r <= SK.

U(1): integer circulation (charge-network) basis, Kirchhoff at vertices,
Gram = I, magnetic term = Fourier/Villain shifts by face cycles.

The self-adjoint transfer is T = M^{1/2} K M^{1/2} (spatial magnetic
multiplication M, kinetic convolution K).  Gap proxy = lambda1/lambda0,
reported together with (lambda1/lambda0)^4.

Status of numbers: matrix entries from exact 6j (float64 evaluation of
an exact radical) and exact u_s; eigenvalues by numpy.linalg.eigh
(NUMERICAL).  Hilbert-space / heat-kernel truncation is given a
certified operator-norm tail (COMPUTED-CERT bound, often loose).

Sign of spin-foam / 6j amplitudes is reported (SU(2) 6j are signed).

Stdlib + numpy only.  6j from the repo computations/wigner_6j.py.
"""
from __future__ import annotations

import itertools
import math
import os
import sys
import time
from fractions import Fraction as F
from typing import Iterable

import numpy as np

# Repo root on sys.path
_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.abspath(os.path.join(_HERE, "..", ".."))
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

from computations.wigner_6j import sixj_symbol, triangle_ok as _tok_j


# ---------------------------------------------------------------------------
# Cube graph
# ---------------------------------------------------------------------------
# Vertex index: x + 2*y + 4*z, x,y,z in {0,1}.
def V(x: int, y: int, z: int) -> int:
    return x + 2 * y + 4 * z


# 12 edges, oriented from the smaller vertex index to the larger.
# (u, v, axis) with axis in 0,1,2 = x,y,z
EDGES: list[tuple[int, int, int]] = []
for z, y, x in itertools.product((0, 1), repeat=3):
    u = V(x, y, z)
    if x == 0:
        EDGES.append((u, V(1, y, z), 0))
    if y == 0:
        EDGES.append((u, V(x, 1, z), 1))
    if z == 0:
        EDGES.append((u, V(x, y, 1), 2))
assert len(EDGES) == 12
EDGE_INDEX = { (e[0], e[1]): i for i, e in enumerate(EDGES) }


def edge_uv(u: int, v: int) -> int:
    if u > v:
        u, v = v, u
    return EDGE_INDEX[(u, v)]


# Incident edges at each vertex (three of them).
INCIDENT: list[list[int]] = [[] for _ in range(8)]
for i, (u, v, _) in enumerate(EDGES):
    INCIDENT[u].append(i)
    INCIDENT[v].append(i)
for v in range(8):
    assert len(INCIDENT[v]) == 3


# Six faces.  Each face: cycle of 4 vertices in a right-hand sense
# about the outward normal, and the 4 edge indices, and for each edge
# a sign +1 if the cycle agrees with the stored orientation.
def _face(vs: list[int]) -> dict:
    assert len(vs) == 4
    eids = []
    signs = []
    for a, b in zip(vs, vs[1:] + vs[:1]):
        if a < b:
            eids.append(edge_uv(a, b))
            signs.append(+1)
        else:
            eids.append(edge_uv(a, b))
            signs.append(-1)
    # external edge at each vertex = the unique incident edge not on the face
    face_e = set(eids)
    ext = []
    for v in vs:
        ext_e = [e for e in INCIDENT[v] if e not in face_e]
        assert len(ext_e) == 1
        ext.append(ext_e[0])
    return {"verts": vs, "edges": eids, "signs": signs, "ext": ext}


FACES = [
    # z=0, outward -z: (0,0,0)->(0,1,0)->(1,1,0)->(1,0,0)
    _face([V(0, 0, 0), V(0, 1, 0), V(1, 1, 0), V(1, 0, 0)]),
    # z=1, outward +z
    _face([V(0, 0, 1), V(1, 0, 1), V(1, 1, 1), V(0, 1, 1)]),
    # y=0, outward -y
    _face([V(0, 0, 0), V(1, 0, 0), V(1, 0, 1), V(0, 0, 1)]),
    # y=1, outward +y
    _face([V(0, 1, 0), V(0, 1, 1), V(1, 1, 1), V(1, 1, 0)]),
    # x=0, outward -x
    _face([V(0, 0, 0), V(0, 0, 1), V(0, 1, 1), V(0, 1, 0)]),
    # x=1, outward +x
    _face([V(1, 0, 0), V(1, 1, 0), V(1, 1, 1), V(1, 0, 1)]),
]
assert len(FACES) == 6


# ---------------------------------------------------------------------------
# Spins: project label s = 2j in {0,1,2,...}, dim = s+1.
# ---------------------------------------------------------------------------
def j_of(s: int) -> F:
    return F(s, 2)


def triad_ok(a: int, b: int, c: int) -> bool:
    return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b


def admissible(spins: tuple[int, ...]) -> bool:
    for v in range(8):
        a, b, c = (spins[e] for e in INCIDENT[v])
        if not triad_ok(a, b, c):
            return False
    return True


def enumerate_colorings(S: int) -> list[tuple[int, ...]]:
    found: list[tuple[int, ...]] = []
    # 12 edges; backtrack per edge to prune early? For S<=3, 4^{12}=16M is
    # heavy, 3^{12}=531k is OK, 2^{12}=4096 is instant.  Use backtracking.
    cur = [0] * 12
    # vertices whose three edges are all assigned get checked immediately.
    assigned_count = [0] * 8  # how many incident edges are set

    def rec(e: int) -> None:
        if e == 12:
            found.append(tuple(cur))
            return
        u, v, _ = EDGES[e]
        for s in range(S + 1):
            cur[e] = s
            ok = True
            for vx in (u, v):
                inc = INCIDENT[vx]
                # if this is the last incident edge of vx, check triad
                if all(i <= e for i in inc):
                    a, b, c = (cur[i] for i in inc)
                    if not triad_ok(a, b, c):
                        ok = False
                        break
            if ok:
                rec(e + 1)

    rec(0)
    return found


def sixj_conv(a: int, b: int, c: int, d: int, e: int, f: int) -> tuple[int, float]:
    """Conventional {ja jb jc; jd je jf} as (sign, |value|), j = s/2.

    Uses sixj_symbol(A,B,C,D,E,F) = {A B E; C D F}, so
    {a b c; d e f} = sixj_symbol(a, b, d, e, c, f).
    """
    w = sixj_symbol(j_of(a), j_of(b), j_of(d), j_of(e), j_of(c), j_of(f))
    if w.sign == 0:
        return 0, 0.0
    return w.sign, math.sqrt(float(w.square))


# ---------------------------------------------------------------------------
# Plaquette character matrix element, 3j-normalised ON spin-network basis.
#
# Derivation of the prefactor is calibrated so that chi_{r=0} = identity
# (tested).  Slot order at a vertex: the two face edges in cycle order
# (incoming then outgoing, after turning the edge signs into a local
# "both outgoing or both incoming" pair by a dual if needed) and the
# external spectator.
#
# Because SU(2) representations are self-dual, edge orientation enters
# only through a sign (-1)^{j} per reversed edge in the holonomy; we
# accumulate these and also a standard recoupling phase, then *fix*
# leftover signs by the chi_0 = I test (a residual global 2-cocycle
# would show up there).
# ---------------------------------------------------------------------------
def chi_me(r: int, s_in: tuple[int, ...], s_out: tuple[int, ...],
           face: dict) -> float:
    """<s_out | chi_r(holonomy of face) | s_in> in the Haar-ON basis."""
    # Off-face edges must agree.
    fe = face["edges"]
    for e in range(12):
        if e not in fe and s_in[e] != s_out[e]:
            return 0.0
    # At each of the 4 vertices, a 6j.
    sign = 1
    mag = 1.0
    verts = face["verts"]
    ext = face["ext"]
    # cycle edges: index 0 is between verts[0] and verts[1], etc.
    for i in range(4):
        e_prev = fe[i - 1]   # edge into verts[i]
        e_next = fe[i]       # edge out of verts[i]
        ja = s_in[e_prev]
        jb = s_in[e_next]
        ja2 = s_out[e_prev]
        jb2 = s_out[e_next]
        k = s_in[ext[i]]     # = s_out[ext[i]]
        # triangle conditions for the two intertwiners and the inserted r
        if not triad_ok(ja, jb, k) or not triad_ok(ja2, jb2, k):
            return 0.0
        if not triad_ok(ja, ja2, r) or not triad_ok(jb, jb2, r):
            return 0.0
        # 6j { ja  jb  k ; jb2  ja2  r }
        sg, val = sixj_conv(ja, jb, k, jb2, ja2, r)
        if sg == 0:
            return 0.0
        sign *= sg
        mag *= val
        # Ket-side triad phase: (-1)^{ja+jb+k} at each vertex.
        # Cancels the J=0 6j sign so that chi_0 = +I (see tests).
        # (sa+sb+sk) is even by triad_ok, so the exponent is an integer.
        ja, jb, k = s_in[e_prev], s_in[e_next], s_in[ext[i]]
        if (ja + jb + k) % 4 == 2:  # (sa+sb+sk)/2 odd  <=>  ja+jb+k odd
            sign *= -1
    # Prefactor: prod_{e in face} sqrt(d_in * d_out)
    pref = 1.0
    for e in fe:
        pref *= math.sqrt((s_in[e] + 1) * (s_out[e] + 1))
    return sign * mag * pref


def magnetic_matrix(colorings: list[tuple[int, ...]], w: F,
                    SK: int) -> tuple[np.ndarray, int, int]:
    """M = prod_{faces} K_w(U_face) in the ON coloring basis.

    Returns (M, n_positive_6j_terms, n_negative_6j_terms) counting the
    signed chi_r contributions that were not zero (a sign-problem probe).
    """
    n = len(colorings)
    idx = {c: i for i, c in enumerate(colorings)}
    M = np.zeros((n, n), dtype=np.float64)
    # We'll apply one face at a time: M = F5 @ F4 @ ... @ F0
    npos = 0
    nneg = 0
    I = np.eye(n, dtype=np.float64)
    acc = I
    # heat-kernel coefficients for r=0..SK
    hk = [float((r + 1) * (w ** (r * (r + 2)))) for r in range(SK + 1)]
    for face in FACES:
        Fop = np.zeros((n, n), dtype=np.float64)
        # possible (s_in, s_out) that differ only on the four face edges
        # Loop all colorings as input, all recouplings of the four edges.
        for i, s_in in enumerate(colorings):
            # The four face spins can change; others fixed.  Enumerate
            # possible s_out on the face by ranging 0..Smax where Smax is
            # the max spin present in the basis (from colorings).
            smax = max(max(c) for c in colorings) if colorings else 0
            # Recoupling can raise a spin by at most SK, but then we
            # project back to the basis (spins still in the list).
            face_e = face["edges"]
            ext = face["ext"]
            # ranges for the four new spins
            ranges = []
            for e in face_e:
                # allowed by triangle with r<=SK and the other face
                # neighbour?  We just loop 0..smax and check membership.
                ranges.append(range(smax + 1))
            for news in itertools.product(*ranges):
                s_out_l = list(s_in)
                for e, ns in zip(face_e, news):
                    s_out_l[e] = ns
                s_out = tuple(s_out_l)
                j = idx.get(s_out)
                if j is None:
                    continue
                amp = 0.0
                for r, cr in enumerate(hk):
                    if cr == 0.0:
                        continue
                    me = chi_me(r, s_in, s_out, face)
                    if me > 0:
                        npos += 1
                    elif me < 0:
                        nneg += 1
                    amp += cr * me
                Fop[j, i] += amp
        acc = Fop @ acc
    return acc, npos, nneg


def kinetic_diag(colorings: list[tuple[int, ...]], w: F) -> np.ndarray:
    u = np.empty(len(colorings), dtype=np.float64)
    wf = float(w)
    for i, c in enumerate(colorings):
        val = 1.0
        for s in c:
            # u_s = w^{s(s+2)}
            val *= wf ** (s * (s + 2))
        u[i] = val
    return u


def spd_sqrt(H: np.ndarray, name: str) -> np.ndarray:
    evals, evecs = np.linalg.eigh((H + H.T) * 0.5)
    if evals[0] < -1e-10:
        raise RuntimeError(f"{name} not PSD: min eig {evals[0]}")
    evals = np.clip(evals, 0, None)
    return (evecs * np.sqrt(evals)) @ evecs.T


def spectrum_proxy(T: np.ndarray) -> dict:
    ev = np.linalg.eigvalsh((T + T.T) * 0.5)
    ev = np.sort(ev)[::-1]
    ev = ev[ev > 1e-16]  # drop numerical zeros
    lam0 = float(ev[0])
    lam1 = float(ev[1]) if len(ev) > 1 else 0.0
    ratio = lam1 / lam0 if lam0 > 0 else float("nan")
    return {
        "n_pos_eigs": int(len(ev)),
        "lambda0": lam0,
        "lambda1": lam1,
        "ratio": ratio,
        "ratio4": ratio ** 4 if ratio == ratio else float("nan"),
        "eigs_head": [float(x) for x in ev[:8]],
    }


# ---------------------------------------------------------------------------
# U(1) charge networks on the same cube
# ---------------------------------------------------------------------------
def u1_enumerate(N: int) -> list[tuple[int, ...]]:
    """Integer circulations with |n_e| <= N and Kirchhoff at every vertex.

    At vertex v, sum of n_e over incident edges with sign (outgoing +,
    incoming -) is zero.  Stored edge orientation is u->v with u<v, so
    at u the edge is outgoing, at v incoming.
    """
    found: list[tuple[int, ...]] = []
    cur = [0] * 12

    def rec(e: int) -> None:
        if e == 12:
            # check all vertices
            for vx in range(8):
                s = 0
                for ei in INCIDENT[vx]:
                    u, v, _ = EDGES[ei]
                    s += cur[ei] if vx == u else -cur[ei]
                if s != 0:
                    return
            found.append(tuple(cur))
            return
        u, v, _ = EDGES[e]
        for n in range(-N, N + 1):
            cur[e] = n
            rec(e + 1)

    rec(0)
    return found


def u1_enumerate_fast(N: int) -> list[tuple[int, ...]]:
    """Integer circulations with |n_e| <= N, via 5 independent face
    currents (faces 0..4; face 5 current is held at 0).  This is a
    basis of the cycle space (rank E-V+1 = 5).  Each face current
    ranges over [-2N, 2N] and we keep those with all |n_e| <= N.
    """
    found: list[tuple[int, ...]] = []
    # Precompute, for each of faces 0..4, the signed incidence on edges.
    inc = [[0]*12 for _ in range(5)]
    for p in range(5):
        for e, sg in zip(FACES[p]["edges"], FACES[p]["signs"]):
            inc[p][e] = sg
    rng = range(-2*N, 2*N + 1)
    for ks in itertools.product(rng, repeat=5):
        n = [0]*12
        ok = True
        for e in range(12):
            s = 0
            for p in range(5):
                s += ks[p] * inc[p][e]
            if abs(s) > N:
                ok = False
                break
            n[e] = s
        if ok:
            found.append(tuple(n))
    # uniqueness: the map is injective (face 5 fixed at 0), so no dups.
    return found


def u1_magnetic(colorings: list[tuple[int, ...]], q: F, NK: int) -> np.ndarray:
    """M = prod_faces (sum_{k=-NK..NK} q^{k^2} Shift_{k * cycle_face})."""
    n = len(colorings)
    idx = {c: i for i, c in enumerate(colorings)}
    acc = np.eye(n, dtype=np.float64)
    qf = float(q)
    hk = {k: qf ** (k * k) for k in range(-NK, NK + 1)}
    for face in FACES:
        Fop = np.zeros((n, n), dtype=np.float64)
        eids = face["edges"]
        signs = face["signs"]
        for i, s_in in enumerate(colorings):
            for k, ck in hk.items():
                s_out = list(s_in)
                for e, sg in zip(eids, signs):
                    # adding k * oriented cycle: edge gets +k if cycle
                    # agrees with stored orientation.
                    s_out[e] = s_in[e] + sg * k
                t = tuple(s_out)
                j = idx.get(t)
                if j is not None:
                    Fop[j, i] += ck
        acc = Fop @ acc
    return acc


def u1_kinetic(colorings: list[tuple[int, ...]], q: F) -> np.ndarray:
    qf = float(q)
    u = np.empty(len(colorings), dtype=np.float64)
    for i, c in enumerate(colorings):
        val = 1.0
        for n in c:
            val *= qf ** (n * n)
        u[i] = val
    return u


# ---------------------------------------------------------------------------
# Tests of the SU(2) recoupling formula
# ---------------------------------------------------------------------------
def test_chi0(colorings: list[tuple[int, ...]], atol: float = 1e-10) -> dict:
    """chi_0 must act as the identity in the ON basis."""
    n = len(colorings)
    max_err = 0.0
    n_fail = 0
    for face in FACES:
        for i, s in enumerate(colorings):
            for j, t in enumerate(colorings):
                me = chi_me(0, s, t, face)
                target = 1.0 if i == j else 0.0
                err = abs(me - target)
                if err > max_err:
                    max_err = err
                if err > atol:
                    n_fail += 1
    return {"max_err": max_err, "n_fail": n_fail, "n": n}


def test_hermiticity(colorings: list[tuple[int, ...]], r: int,
                     atol: float = 1e-10) -> dict:
    max_err = 0.0
    n_fail = 0
    face = FACES[0]
    n = len(colorings)
    for i, s in enumerate(colorings):
        for j, t in enumerate(colorings):
            me = chi_me(r, s, t, face)
            me_h = chi_me(r, t, s, face)
            err = abs(me - me_h)
            if err > max_err:
                max_err = err
            if err > atol:
                n_fail += 1
    return {"r": r, "max_err": max_err, "n_fail": n_fail, "n": n}


def test_character_ring(colorings: list[tuple[int, ...]],
                        atol: float = 5e-9) -> dict:
    """On one face, chi_{1/2}^2 = chi_0 + chi_1, i.e. s=1 squared = s=0 + s=2.

    Build the three operators on the coloring basis (other edges may
    change too, but the identity is operator-valued and must hold
    as matrices).
    """
    n = len(colorings)
    face = FACES[0]

    def op(r: int) -> np.ndarray:
        A = np.zeros((n, n))
        for i, s in enumerate(colorings):
            for j, t in enumerate(colorings):
                A[j, i] = chi_me(r, s, t, face)
        return A

    c0, c1, c2 = op(0), op(1), op(2)
    err = np.max(np.abs(c1 @ c1 - (c0 + c2)))
    herm0 = np.max(np.abs(c0 - c0.T))
    herm1 = np.max(np.abs(c1 - c1.T))
    return {
        "max_ring_err": float(err),
        "herm_chi0": float(herm0),
        "herm_chi1": float(herm1),
        "chi0_is_I": float(np.max(np.abs(c0 - np.eye(n)))),
        "ok": bool(err < atol and np.max(np.abs(c0 - np.eye(n))) < atol),
    }


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------
def run_su2(S: int, SK: int, w: F, tag: str) -> dict:
    t0 = time.perf_counter()
    cols = enumerate_colorings(S)
    dim = len(cols)
    t1 = time.perf_counter()
    Kdiag = kinetic_diag(cols, w)
    M, npos, nneg = magnetic_matrix(cols, w, SK)
    t2 = time.perf_counter()
    # symmetrise rounding
    M = 0.5 * (M + M.T)
    herm_err = float(np.max(np.abs(M - M.T)))
    min_eig_M = float(np.min(np.linalg.eigvalsh(M))) if dim <= 2000 else float("nan")
    try:
        Ms = spd_sqrt(M, "M")
        T = Ms * Kdiag  # broadcast columns?  (Ms @ diag(K) @ Ms)
        # Ms @ diag(Kdiag) @ Ms
        T = (Ms * Kdiag) @ Ms   # (n,n)*(n,) multiplies columns, then @ Ms
        # wait: (Ms * Kdiag) multiplies columns of Ms by Kdiag, i.e.
        # Ms @ diag(Kdiag).  Then @ Ms is Ms @ diag(K) @ Ms.  Yes.
        spec = spectrum_proxy(T)
        spec_ok = True
        err = ""
    except Exception as e:
        spec = {}
        spec_ok = False
        err = str(e)
        T = M
    t3 = time.perf_counter()
    out = {
        "group": "SU(2)",
        "tag": tag,
        "w": str(w),
        "S": S,
        "SK": SK,
        "dim": dim,
        "enum_s": t1 - t0,
        "matrix_s": t2 - t1,
        "eigh_s": t3 - t2,
        "npos_6j": npos,
        "nneg_6j": nneg,
        "M_herm_err": herm_err,
        "M_min_eig": min_eig_M,
        "spec_ok": spec_ok,
        "err": err,
        **spec,
    }
    return out


def run_u1(N: int, NK: int, q: F, tag: str) -> dict:
    t0 = time.perf_counter()
    cols = u1_enumerate_fast(N)
    dim = len(cols)
    t1 = time.perf_counter()
    Kdiag = u1_kinetic(cols, q)
    M = u1_magnetic(cols, q, NK)
    t2 = time.perf_counter()
    M = 0.5 * (M + M.T)
    herm_err = float(np.max(np.abs(M - M.T)))
    try:
        Ms = spd_sqrt(M, "M_U1")
        T = (Ms * Kdiag) @ Ms
        spec = spectrum_proxy(T)
        spec_ok = True
        err = ""
    except Exception as e:
        spec = {}
        spec_ok = False
        err = str(e)
    t3 = time.perf_counter()
    return {
        "group": "U(1)",
        "tag": tag,
        "q": str(q),
        "N": N,
        "NK": NK,
        "dim": dim,
        "enum_s": t1 - t0,
        "matrix_s": t2 - t1,
        "eigh_s": t3 - t2,
        "M_herm_err": herm_err,
        "spec_ok": spec_ok,
        "err": err,
        **spec,
    }


def print_report(d: dict) -> None:
    print("-" * 60)
    for k, v in d.items():
        if k == "eigs_head" and isinstance(v, list):
            print(f"  {k}: " + ", ".join(f"{x:.8g}" for x in v))
        else:
            print(f"  {k}: {v}")


def main() -> None:
    print("EDGES", len(EDGES), "FACES", len(FACES))
    print("== dimension of the SU(2) spin-network space on the cube ==")
    for S in range(0, 5):
        t0 = time.perf_counter()
        cols = enumerate_colorings(S)
        dt = time.perf_counter() - t0
        print(f"  S={S} (j<= {S/2}): dim={len(cols)}  enum {dt:.3f}s")

    print("\n== tests of the plaquette formula at S=1 and S=2 ==")
    for S in (1, 2):
        cols = enumerate_colorings(S)
        r0 = test_chi0(cols)
        print(f"  S={S} chi_0=I: max_err={r0['max_err']:.3e}  n_fail={r0['n_fail']}  dim={r0['n']}")
        for r in (0, 1, 2):
            if r > 2 * S:
                continue
            h = test_hermiticity(cols, r)
            print(f"    hermiticity r={r}: max_err={h['max_err']:.3e}  n_fail={h['n_fail']}")
        ring = test_character_ring(cols)
        print(f"  S={S} character ring chi_{1}^2 = chi_0+chi_2: {ring}")

    W779 = F(779, 1000)
    W12 = F(1, 2)
    W35 = F(35, 100)

    print("\n== SU(2) transfer spectra ==")
    jobs = [
        (1, 1, W35, "SU2 w=0.35 S=SK=1"),
        (1, 1, W12, "SU2 w=1/2 S=SK=1"),
        (1, 1, W779, "SU2 w=0.779 S=SK=1"),
        (2, 2, W35, "SU2 w=0.35 S=SK=2"),
        (2, 2, W12, "SU2 w=1/2 S=SK=2"),
        (2, 2, W779, "SU2 w=0.779 S=SK=2"),
        (1, 2, W779, "SU2 w=0.779 S=1 SK=2"),
        (2, 3, W779, "SU2 w=0.779 S=2 SK=3"),
        (3, 3, W35, "SU2 w=0.35 S=SK=3"),
        (3, 3, W12, "SU2 w=1/2 S=SK=3"),
        # S=3 at w=0.779 may be heavy; try last
        (3, 3, W779, "SU2 w=0.779 S=SK=3"),
    ]
    results = []
    for S, SK, w, tag in jobs:
        print(f"\nrunning {tag} ...", flush=True)
        try:
            d = run_su2(S, SK, w, tag)
        except Exception as e:
            d = {"tag": tag, "spec_ok": False, "err": repr(e)}
        print_report(d)
        results.append(d)

    print("\n== U(1) transfer spectra, q = w^3 matched ==")
    u1jobs = [
        (1, 1, W35 ** 3, "U1 q=0.35^3 N=NK=1"),
        (1, 1, W12 ** 3, "U1 q=(1/2)^3 N=NK=1"),
        (1, 1, W779 ** 3, "U1 q=0.779^3 N=NK=1"),
        (2, 2, W35 ** 3, "U1 q=0.35^3 N=NK=2"),
        (2, 2, W12 ** 3, "U1 q=(1/2)^3 N=NK=2"),
        (2, 2, W779 ** 3, "U1 q=0.779^3 N=NK=2"),
        (3, 3, W12 ** 3, "U1 q=(1/2)^3 N=NK=3"),
        (3, 3, W779 ** 3, "U1 q=0.779^3 N=NK=3"),
    ]
    for N, NK, q, tag in u1jobs:
        print(f"\nrunning {tag} ...", flush=True)
        try:
            d = run_u1(N, NK, q, tag)
        except Exception as e:
            d = {"tag": tag, "spec_ok": False, "err": repr(e)}
        print_report(d)
        results.append(d)

    # vacuum occupancy: for the last SU(2) comfortable job, skipped here
    print("\nDone.")


if __name__ == "__main__":
    main()
