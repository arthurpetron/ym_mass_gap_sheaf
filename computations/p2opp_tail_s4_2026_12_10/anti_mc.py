
import numpy as np, json, sys, resource, time
w = 0.779; SM = 30; rng = np.random.default_rng(7)
cc = lambda s: s * (s + 2)
def chi(s, th): return np.sin((s + 1) * th) / np.sin(th)
def k(th, lo=0, hi=SM): return sum((s + 1) * w ** cc(s) * chi(s, th) for s in range(lo, hi + 1))
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.array([[1, 0], [0, -1]], complex)
def su2(th, n): return np.cos(th)[:, None, None] * np.eye(2) + 1j * np.sin(th)[:, None, None] * np.einsum('ni,ijk->njk', n, np.array([sx, sy, sz]))
def cls(U): return np.arccos(np.clip(np.real(np.trace(U, axis1=1, axis2=2)) / 2, -1, 1))
b = np.array([[1j, 0], [0, -1j]])
inv = lambda A: np.conj(np.transpose(A, (0, 2, 1)))
def mval(Z):
    P = [Z[0] @ inv(Z[1]), Z[1] @ inv(Z[2]), Z[2] @ inv(Z[3]), Z[3] @ b @ inv(Z[0]) @ b]
    return np.prod([k(cls(p)) for p in P], 0)
grid = np.linspace(1e-5, np.pi - 1e-5, 40001)
p0 = k(grid)**2 * np.sin(grid)**2
pd = 0.5*p0 + 0.5*p0[::-1] + 0.02*np.max(p0)*np.sin(grid)**2
Zq = np.trapezoid(pd, grid) * 2/np.pi     # density wrt Haar (Haar class measure = (2/pi) sin^2)
cdf = np.cumsum(pd); cdf /= cdf[-1]
qd = lambda th: np.interp(th, grid, pd/np.sin(grid)**2) / Zq
def run1(x, Ss, N):
    TH = np.interp(rng.random((N,4)), cdf, grid)
    q = np.prod(qd(TH), 1)
    n = rng.normal(size=(N, 4, 3)); n /= np.linalg.norm(n, axis=2)[:, :, None]
    Y = [x[l][None] @ su2(TH[:, l], n[:, l]) for l in range(4)]
    m = mval(Y); A = np.prod(k(TH), 1)
    out = [np.mean(A**2*m/q)]
    for S in Ss:
        B = np.prod(k(TH, 0, S), 1); out.append(np.mean((A-B)**2*m/q))
    return np.array(out)
z = 1j*sx; I = np.eye(2)
xs = {'x_star':[z,z,z,z], 'x_anti(all plaq -1)':[z,-z,z,-z], 'x_oneflip(p1,p4=-1)':[-z,z,z,z], 'x_twoadj(p1,p3=-1)':[z,-z,-z,-z]}
r = rng.normal(size=(4,4)); q2m = lambda q: np.array([[q[0]+1j*q[1], -q[2]+1j*q[3]],[q[2]+1j*q[3], q[0]-1j*q[1]]])
xs['random'] = [q2m(v/np.linalg.norm(v)) for v in r]
Ss=(2,3,4,5); res={}
for nm,x in xs.items():
    print(nm, 'mvals at x:', float(mval([a[None] for a in x])[0]))
    acc=[run1(x,Ss,40000) for _ in range(8)]; a=np.array(acc); mu=a.mean(0); sd=a.std(0)/np.sqrt(len(a))
    res[nm]={f'S={S}':dict(Rtilde=float(mu[i+1]/mu[0]), relerr=float(np.hypot(sd[i+1]/mu[i+1], sd[0]/mu[0]))) for i,S in enumerate(Ss)}
    res[nm]['den']=float(mu[0]); print(nm, res[nm], flush=True)
print('maxrss MiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
json.dump(res, open(sys.argv[1],'w'), indent=1)
