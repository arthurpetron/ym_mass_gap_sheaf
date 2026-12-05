#!/usr/bin/env python3
"""Generate the kernel-checked W1 matrix-block certificate modules (lean/YMGap/RG/W1Psd/Data, Check).

Input: certificate_C46_t6.json + certificate_C46_t6_data.npz (branch ladder-math-2026-11-30,
scripts/w1cert/, commit f0e44584).  Usage:  python3 gen_w1psd_lean.py <w1cert_dir> <lean_root>
Everything written is exact integer data; every inequality the Lean kernel will check is first
re-verified here in exact arithmetic (Fractions / Python ints).  Deterministic (no randomness).

Objects (all exact):
  Mz[i][j]  = M~[i,j] * 2^62  (M~ entries are binary64 values; all lie on the 2^-62 grid; |Mz| < 2^64)
  e_i       = round((c_i/2) * log2(1000/779)),  emax = 8;  P = diag(2^-e_i) ~ K^{1/2}
  u~_i      = round(2^30 * 2^-e_i * v0_i / d_i)   (deflation vector u_i = u~_i 2^{e_i} / 2^30, tau = 4)
  gd_i      = floor(2^62 (mu1 (1000/779)^{c_i} - epsM))     (diagonal lowered: sound)
  gz[i][j]  = [i=j] gd_i - Mz[i][j] + u~_i u~_j 2^{e_i+e_j+4}      ( = 2^62 * Gmat(mu1,4,u) off-diagonal )
  Hz[i][j]  = gz[i][j] 2^{8-e_i} 2^{8-e_j}                         ( = 2^78 P G P, congruent to gz )
  R         = round(2^39 chol(Hz/2^78 - s I)),  sI = round(5e-8 * 2^78)
  check:    sum_{i,j} |Hz - R R^T - sI delta| <= sI           (full rows, per chunk)
  zStar_i   = y_i 2^E 779^{c_i} 1000^{44-c_i},  y = fl(v0/d) exactly as in check_certificate.py
  ErUp      = ceil(Er * 2^90)  (entrywise upper bounds of the trusted float error bounds)
"""
import sys, os, json, math, hashlib
import numpy as np
from fractions import Fraction as Fr
sys.set_int_max_str_digits(10 ** 8)
src, root = sys.argv[1], sys.argv[2]
cert = json.load(open(os.path.join(src, 'certificate_C46_t6.json')))
npz = os.path.join(src, 'certificate_C46_t6_data.npz')
z = np.load(npz)
M, Er, v0 = z['M'], z['Er'], z['v0']
nets = [tuple(int(a) for a in x) for x in z['nets']]
n = len(nets); assert n == 322
w = Fr(779, 1000)
cs = [sum(s * (s + 2) for s in sg) for sg in nets]
assert max(cs) <= 44
epsM = Fr(cert['eps_M']); mu1 = Fr(cert['lambda1_A_upper']); l0 = Fr(cert['lambda0_A_lower'])
assert np.array_equal(M, M.T) and np.array_equal(Er, Er.T)

# --- exact M~
Mz = [[int(Fr(float(M[i, j])) * 2 ** 62) for j in range(n)] for i in range(n)]
assert all(Fr(Mz[i][j], 2 ** 62) == Fr(float(M[i, j])) for i in range(n) for j in range(n))
assert all(abs(x) < 2 ** 64 for r in Mz for x in r)
# --- scaling, deflation, diagonal
e = [round((c / 2) * math.log2(1000 / 779)) for c in cs]; assert max(e) <= 8 and min(e) >= 0
d = np.array([float(w) ** (c / 2) for c in cs]); uv = v0 / d
uS = [int(round(float(uv[i]) * 2 ** 30 * 2.0 ** (-e[i]))) for i in range(n)]
def floorF(q): return q.numerator // q.denominator
gd = [floorF(2 ** 62 * (mu1 * (1 / w) ** cs[i] - epsM)) for i in range(n)]
def gz(i, j): return (gd[i] if i == j else 0) - Mz[i][j] + uS[i] * uS[j] * 2 ** (e[i] + e[j] + 4)
Hz = [[gz(i, j) * 2 ** (8 - e[i]) * 2 ** (8 - e[j]) for j in range(n)] for i in range(n)]
# Gmat check (Fractions): off-diagonal equality and diagonal domination
uQ = [Fr(uS[i] * 2 ** e[i], 2 ** 30) for i in range(n)]
for i in range(n):
    Gii = (mu1 * (1 / w) ** cs[i] - epsM) - Fr(Mz[i][i], 2 ** 62) + 4 * uQ[i] * uQ[i]
    assert Fr(gz(i, i), 2 ** 62) <= Gii
for i in range(0, n, 37):
    for j in range(n):
        if i != j: assert Fr(gz(i, j), 2 ** 62) == -Fr(Mz[i][j], 2 ** 62) + 4 * uQ[i] * uQ[j]
# --- Cholesky certificate
T = 78; RB = 39; sI = int(round(5e-8 * 2 ** T))
Hf = np.array([[Hz[i][j] / 2.0 ** T for j in range(n)] for i in range(n)])
Lc = np.linalg.cholesky(Hf - (sI / 2.0 ** T) * np.eye(n))
R = [[int(round(Lc[i, k] * 2 ** RB)) if k <= i else 0 for k in range(n)] for i in range(n)]
C = 2 ** 42; B = 96; X = 2 ** B
assert all(0 <= x + C < 2 ** 43 for r in R for x in r)
assert n * (2 ** 43 * 2 ** 44) < X
# chunks: equal row counts
NCH = 8
bnd = [round(n * k / NCH) for k in range(NCH + 1)]
rowE = []
for i in range(n):
    Ri = R[i]; tot = 0
    for j in range(n):
        dot = sum(a * b for a, b in zip(Ri, R[j]))
        tot += abs(Hz[i][j] - dot - (sI if i == j else 0))
    rowE.append(tot)
chunkB = [sum(rowE[bnd[k]:bnd[k + 1]]) for k in range(NCH)]
assert sum(chunkB) <= sI, (sum(chunkB), sI)
print('PSD: sum|E|/s = %.4f' % (sum(chunkB) / sI), file=sys.stderr)
# --- Rayleigh vector (exactly the checker's y)
y = [Fr(float(v0[i] / d[i])) for i in range(n)]
E2 = max(q.denominator.bit_length() - 1 for q in y)
assert all((q * 2 ** E2).denominator == 1 for q in y)
zS = [int(y[i] * 2 ** E2) * 779 ** cs[i] * 1000 ** (44 - cs[i]) for i in range(n)]
quad = sum(zS[i] * sum(Mz[i][j] * zS[j] for j in range(n)) for i in range(n))
ZZ = sum(x * x for x in zS)
DK = sum(zS[i] * zS[i] * 1000 ** cs[i] * 779 ** (44 - cs[i]) for i in range(n))
lhs = l0 * Fr(DK, 779 ** 44); rhs = Fr(quad, 2 ** 62) - epsM * ZZ
assert DK > 0 and lhs <= rhs
print('Rayleigh margin rel %.3e' % float((rhs - lhs) / rhs), file=sys.stderr)
# --- ErUp
def ceilF(q): return -((-q.numerator) // q.denominator)
Erz = [[ceilF(Fr(float(Er[i, j])) * 2 ** 90) for j in range(n)] for i in range(n)]
assert all(Fr(Erz[i][j], 2 ** 90) >= Fr(float(Er[i, j])) for i in range(n) for j in range(n))
assert all(0 <= x < 2 ** 64 for r in Erz for x in r)
frob = sum(x * x for r in Erz for x in r)
assert Fr(frob, 2 ** 180) <= epsM * epsM
print('Frob: sum ErUp^2 / epsM^2 = %.12f' % float(Fr(frob, 2 ** 180) / epsM ** 2), file=sys.stderr)

# --- packing
def pack(vals, bits, off):
    x = 0
    for k, v in enumerate(vals):
        assert 0 <= v + off < 2 ** bits; x |= (v + off) << (bits * k)
    return x
BM, offM = 72, 2 ** 70
mP = [pack(Mz[i][:i + 1], BM, offM) for i in range(n)]
aP = [pack(R[i], B, C) for i in range(n)]
bP = [pack(R[i][::-1], B, C) for i in range(n)]
eP = [pack([Erz[i][j] for j in range(i + 1)], 64, 0) for i in range(n)]

hdr = "-- GENERATED by scripts/w1psd/gen_w1psd_lean.py from certificate_C46_t6_data.npz (sha256 %s). Do not edit.\n" % \
    hashlib.sha256(open(npz, 'rb').read()).hexdigest()
D = os.path.join(root, 'YMGap/RG/W1Psd/Data'); os.makedirs(D, exist_ok=True)
CK = os.path.join(root, 'YMGap/RG/W1Psd/Check'); os.makedirs(CK, exist_ok=True)
def L(xs): return "[" + ",\n  ".join(str(x) for x in xs) + "]"
for k in range(NCH):
    lo, hi = bnd[k], bnd[k + 1]
    s = hdr + "namespace YMGap.RG.W1Psd.Data.C%d\n" % k
    s += "/-- rows %d..%d of the lower triangle of `Mz = 2^62·M~`, 72-bit fields, offset 2^70. -/\n" % (lo, hi - 1)
    s += "def mRows : List Nat := " + L(mP[lo:hi]) + "\n"
    s += "/-- rows of the certificate factor `R` (forward), 96-bit fields, offset 2^42. -/\n"
    s += "def aRows : List Nat := " + L(aP[lo:hi]) + "\n"
    s += "/-- the same rows reversed (field `L-1-k` = field `k` of `aRows`; kernel-checked). -/\n"
    s += "def bRows : List Nat := " + L(bP[lo:hi]) + "\n"
    s += "/-- rows of the lower triangle of `ceil(2^90·Er)`, 64-bit fields. -/\n"
    s += "def erRows : List Nat := " + L(eP[lo:hi]) + "\n"
    s += "end YMGap.RG.W1Psd.Data.C%d\n" % k
    open(os.path.join(D, 'C%d.lean' % k), 'w').write(s)
s = hdr + "namespace YMGap.RG.W1Psd.Data\n"
s += "/-- the 322 cube spin networks (doubled spins on the 12 edges), certificate order. -/\n"
s += "def nets : List (List Nat) := [" + ",\n  ".join("[" + ",".join(map(str, sg)) + "]" for sg in nets) + "]\n"
s += "def eL : List Nat := [" + ",".join(map(str, e)) + "]\n"
s += "def uL : List Int := [" + ",".join(map(str, uS)) + "]\n"
s += "def gdL : List Int := [" + ",\n  ".join(map(str, gd)) + "]\n"
s += "def zL : List Int := [" + ",\n  ".join(map(str, zS)) + "]\n"
s += "def sI : Int := %d\n" % sI
s += "def bnd : List Nat := [" + ",".join(map(str, bnd)) + "]\n"
s += "def chunkB : List Int := [" + ",".join(map(str, chunkB)) + "]\n"
s += "end YMGap.RG.W1Psd.Data\n"
open(os.path.join(D, 'Small.lean'), 'w').write(s)
json.dump(dict(bnd=bnd, chunkB=chunkB, sI=sI, nch=NCH), open(os.path.join(D, 'meta.json'), 'w'))
print('bnd', bnd, 'sI', sI, file=sys.stderr)

# --- per-chunk kernel-check modules and their assembly
for k in range(NCH):
    lo, hi = bnd[k], bnd[k + 1]
    s = "import YMGap.RG.W1Psd.Defs\n" + hdr.replace('-- ', '-- (check module) ', 1)
    s += "/-\n# W1Psd.Check.C%d — kernel checks (`decide +kernel`) for rows %d..%d: packed-row validity and\n" % (k, lo, hi - 1)
    s += "`Σ_{i∈[%d,%d)} Σ_{j<322} |Hz_ij − (R Rᵀ)_ij − s δ_ij| ≤ %d` (packed-product form `rowK`).  U(1)-true.\n-/\n" % (lo, hi, chunkB[k])
    s += "namespace YMGap.RG.W1Psd\nset_option maxRecDepth 100000\n\n"
    s += "theorem valid_%d : allR %d %d validRow = true := by decide +kernel\n\n" % (k, lo, hi - lo)
    s += "theorem psd_%d : rangeZ %d %d rowK ≤ %d := by decide +kernel\n\n" % (k, lo, hi, chunkB[k])
    s += "end YMGap.RG.W1Psd\n"
    open(os.path.join(CK, 'C%d.lean' % k), 'w').write(s)
s = "import YMGap.RG.W1Psd.Bridge\n" + "".join("import YMGap.RG.W1Psd.Check.C%d\n" % k for k in range(NCH))
s += hdr.replace('-- ', '-- (assembly) ', 1)
s += "/-\n# W1Psd.Check.Assemble — combines the %d chunk checks: every packed row is valid, and the total\n" % NCH
s += "`Σ_i rowK i ≤ sI`.  PROVED from the kernel-checked chunks (no new computation).  U(1)-true.\n-/\n"
s += "namespace YMGap.RG.W1Psd\nset_option autoImplicit false\n\n"
s += "theorem valid_all : ∀ i, i < 322 → validRow i = true := by\n  intro i hi\n"
for k in range(NCH):
    lo, hi = bnd[k], bnd[k + 1]
    prev = "(Nat.zero_le i)" if k == 0 else "(Nat.le_of_not_lt h%d)" % (k - 1)
    cur = ("h%d" % k) if k < NCH - 1 else "hi"
    tac = ("have h := allR_spec valid_%d (i - %d) (Nat.sub_lt_left_of_lt_add %s %s); "
           "rwa [Nat.add_sub_of_le %s] at h" % (k, lo, prev, cur, prev))
    if k < NCH - 1:
        s += "  by_cases h%d : i < %d\n  · %s\n" % (k, hi, tac)
    else:
        s += "  %s\n" % tac
s += "\ntheorem rowK_total : sumZ 322 rowK ≤ sI := by\n"
for k in range(NCH):
    lo, hi = bnd[k], bnd[k + 1]
    s += "  have e%d := sumZ_eq_range (show %d ≤ %d by decide) rowK\n" % (k, lo, hi)
    s += "  have p%d := psd_%d\n" % (k, k)
acc = "(Int.le_refl 0)"
for k in range(NCH):
    acc = "(Int.add_le_add %s p%d)" % (acc, k)
s += "  have hs : sI = %d := rfl\n  simp only [sumZ_zero] at e0\n" % sI
s += "  rw [%s, hs]\n" % ", ".join("e%d" % k for k in reversed(range(NCH)))
s += "  exact Int.le_trans %s (by decide)\n\nend YMGap.RG.W1Psd\n" % acc
open(os.path.join(CK, 'Assemble.lean'), 'w').write(s)
