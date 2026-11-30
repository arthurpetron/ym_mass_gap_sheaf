import sys; sys.argv=['x','24','6']
src=open('certify.py').read().split('# --- 4.')[0]
exec(src)
uvec = v0 / d; tau = Fr(2) * fr(ev[0]) + 1
for mu in (0.06, 0.1, 0.5):
    print(mu, psd_cert(Fr(mu), tau, uvec))
G = np.array([[float(-Mf[i][j] + (Fr(0.1)*w**(-cs[i]) if i==j else 0) + tau*fr(uvec[i])*fr(uvec[j])) for j in range(n)] for i in range(n)])
print(np.linalg.eigvalsh(G)[:3])
