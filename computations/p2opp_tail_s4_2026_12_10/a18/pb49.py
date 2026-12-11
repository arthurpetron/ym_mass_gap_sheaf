"""A49 sec. 2 pass B: Cauchy-DFT of Z(z) = (c+1)P_0(T(z)) - T(z)^7/lam0(z)^7 (b00: Perron right/left eigvecs by certified inverse iteration; other blocks T^7 only)
on z_j = s + r e^{2 pi i j/N}, j = 0..N/2 (conjugate symmetry Z(conj z) = Z(z)^*), Zhat_n = (1/N) sum_{j<N} Z(z_j) w^{-jn}, n = 2..N-1 (Hermitian).
Writes Zhat_n (n < NL) to /tmp/ym35/a49/<tag>/Z<n>.bin (block layout of Aq.bin), Frobenius ||Zhat_n||_F, ||Zhat_n - Zhat_n^*||_F -> <tag>/pb.json.
usage: pb49.py s r N NL tag"""
import sys, scipy.linalg as sl
exec(open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18/common49.py').read())
s, r, N, NL, tag = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
D = '/tmp/ym35/a49/' + tag; os.makedirs(D, exist_ok=True); t00 = time.time(); H2 = N // 2
S1 = json.load(open('/tmp/ym35/a49/st1_' + tag + '.json')); l0s, l1s = S1['l0'], S1['l1']
z = s + r * np.exp(2j * np.pi * np.arange(H2 + 1) / N); NS = list(range(2, N))
W = np.exp(-2j * np.pi / N)
cf = np.zeros((len(NS), H2 + 1), complex); cg = np.zeros((len(NS), H2 + 1), complex)   # Zhat_n = sum_j cf[n,j] Z_j + cg[n,j] Z_j^*
for a, n in enumerate(NS):
    for j in range(H2 + 1):
        cf[a, j] = W ** (j * n) / N
        if 0 < j < H2: cg[a, j] = W ** (-j * n) / N
FO = {n: open(f'{D}/Z{n}.bin', 'w+b') for n in NS if n < NL}
for f in FO.values(): f.truncate(tot * 16)
fro2 = np.zeros(len(NS)); herm2 = np.zeros(len(NS)); lam = None; perron = []
order = [B00] + [b for b in range(NB) if b != B00]
def wr(b, n, i0, X):
    if n < NL: f = FO[n]; m = B[b]['m']; f.seek((int(off[b]) + i0 * m) * 16); f.write(np.ascontiguousarray(X).tobytes())
for b in order:
    m = B[b]['m']; A = load(b); disk = m > 720
    if not disk: acc = np.zeros((len(NS), m, m), complex)
    else: fz = open(D + '/zj.tmp', 'w+b'); fh = open(D + '/zh.tmp', 'w+b')
    if b == B00: lam = np.zeros(H2 + 1, complex); v = np.load('/tmp/ym35/a49/v0_' + tag + '.npy').astype(complex); u = v.copy(); sig = l0s
    for j in range(H2 + 1):
        T = Tz(A, z[j]); X = T @ T; X = X @ T; X = X @ X; X = X @ T   # T^7
        if b == B00:
            for it in range(8):
                lu = sl.lu_factor(T - sig * np.eye(m), check_finite=False)
                v = sl.lu_solve(lu, v, check_finite=False); v /= np.linalg.norm(v); u = sl.lu_solve(lu, u, trans=1, check_finite=False); u /= np.linalg.norm(u)
                l = (u @ (T @ v)) / (u @ v); rr = float(np.linalg.norm(T @ v - l * v)); rl = float(np.linalg.norm(u @ T - l * u))
                sig = l
                if rr < 1e-13 * abs(l) and rl < 1e-13 * abs(l): break
            lam[j] = l; P = np.outer(v, u) / (u @ v)
            perron.append(dict(j=j, lam=[l.real, l.imag], res_right=rr, res_left=rl, dist_l0=float(abs(l - l0s)), gap_half=(l0s - l1s) / 2,
                               P2_minus_P=float(np.abs(P @ P - P).max()), TP_minus_lamP=float(np.abs(T @ P - l * P).max()), PT_minus_lamP=float(np.abs(P @ T - l * P).max()), Pop=float(np.linalg.norm(v) * np.linalg.norm(u) / abs(u @ v)), iters=it + 1))
            Z = (1 + C0) * P - X / l ** 7; del P
        else: Z = X / (-lam[j] ** 7)
        del T, X
        if not disk:
            ZH = Z.conj().T
            for a in range(len(NS)):
                acc[a] += cf[a, j] * Z
                if cg[a, j] != 0: acc[a] += cg[a, j] * ZH
            del ZH
        else:
            fz.seek(j * m * m * 16); fz.write(Z.tobytes()); fh.seek(j * m * m * 16); fh.write(np.ascontiguousarray(Z.conj().T).tobytes())
        del Z
    del A
    if not disk:
        for a, n in enumerate(NS):
            Y = acc[a]; fro2[a] += np.vdot(Y, Y).real; herm2[a] += float(np.linalg.norm(Y - Y.conj().T)) ** 2; wr(b, n, 0, Y)
        del acc
    else:
        fz.flush(); fh.flush(); ch = 96 if N <= 48 else 40   # A51: row-chunk of the disk DFT (pure memory knob; N=64 with ch=96 exceeded the 1 GiB AS cap)
        for i0 in range(0, m, ch):
            i1 = min(m, i0 + ch); c = i1 - i0; Zr = np.empty((H2 + 1, c, m), complex); Zc = np.empty((H2 + 1, c, m), complex)
            for j in range(H2 + 1):
                fz.seek((j * m * m + i0 * m) * 16); Zr[j] = np.frombuffer(fz.read(c * m * 16), complex).reshape(c, m)
                fh.seek((j * m * m + i0 * m) * 16); Zc[j] = np.frombuffer(fh.read(c * m * 16), complex).reshape(c, m)
            Y = np.tensordot(cf, Zr, 1) + np.tensordot(cg, Zc, 1); del Zr, Zc
            for a, n in enumerate(NS):
                fro2[a] += np.vdot(Y[a], Y[a]).real; wr(b, n, i0, Y[a])
            del Y
        fz.close(); fh.close()
        # hermiticity of the written big-block coefficients (n < NL), Frobenius
        for n in NS:
            if n < NL:
                f = FO[n]; f.flush(); f.seek(int(off[b]) * 16); Y = np.frombuffer(f.read(m * m * 16), complex).reshape(m, m); herm2[n - 2] += float(np.linalg.norm(Y - Y.conj().T)) ** 2; del Y
    if b == B00: print('PERRON', json.dumps(perron[0]), json.dumps(perron[-1]), flush=True)
    if order.index(b) % 20 == 0: print('blk', b, m, round(time.time() - t00, 1), flush=True); res(f'b{b}')
for f in FO.values(): f.close()
for p in ('zj.tmp', 'zh.tmp'):
    if os.path.exists(D + '/' + p): os.remove(D + '/' + p)
out = dict(s=s, r=r, N=N, NL=NL, n=NS, fro=[float(np.sqrt(x)) for x in fro2], herm_fro=[float(np.sqrt(x)) for x in herm2], perron=perron,
           lam=[[float(x.real), float(x.imag)] for x in lam])
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(D + '/pb.json', 'w'), indent=1); print('DONE', json.dumps(dict(fro=out['fro'][:12])), flush=True); res('end')
