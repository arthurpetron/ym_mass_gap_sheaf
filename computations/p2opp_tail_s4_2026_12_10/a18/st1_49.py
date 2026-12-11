"""A49 stage 1 (per Cauchy centre s, real): eigvalsh of every charge block T_b(s) (Hermitian), ||T_b(s)||_op, ||T_b(s)^7||_F, b00 Perron data,
Frobenius norms ||A_{q,b}||_F; crude certified Frobenius disc bound M_Z(R) = sup_{|z-s|<=R} ||Z(z)||_F, Z = (c+1)P_0(T) - T^7/lam0^7 (A49 sec. 1 lemma),
and timing of one complex T_b(z)^7.  rigorous* (float).  usage: st1_49.py s  -> /tmp/ym35/a49/st1_<tag>.json"""
import sys
exec(open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18/common49.py').read())
s = float(sys.argv[1]); tag = sys.argv[2]; t00 = time.time(); out = dict(s=s, b00=B00, blocks=[])
for b in range(NB):
    A = load(b); T = Tz(A, s); T = 0.5 * (T + T.conj().T)
    if b == B00:
        w, V = np.linalg.eigh(T); out['l0'] = float(w[-1]); out['l1'] = float(w[-2]); np.save('/tmp/ym35/a49/v0_' + tag + '.npy', V[:, -1]); del V
        t = time.time(); X = Tz(A, s + 0.05j); X2 = X @ X; X3 = X2 @ X; X6 = X3 @ X3; X7 = X6 @ X; out['t_T7_b00_s'] = time.time() - t; del X, X2, X3, X6, X7
    else: w = np.linalg.eigvalsh(T)
    fq = [float(np.linalg.norm(A[q])) for q in range(7)]
    out['blocks'].append(dict(b=b, m=B[b]['m'], op=float(np.abs(w).max()), F7=float(np.sqrt(np.sum(np.abs(w) ** 14))), fq=fq, nA=B[b]['nA'])); del A, T
    if b % 30 == 0: print('b', b, round(time.time() - t00, 1), flush=True)
json.dump(out, open('/tmp/ym35/a49/st1_' + tag + '.json', 'w')); print('DONE', time.time() - t00, out['l0'], out['l1'], out['t_T7_b00_s'], flush=True); res('end')
