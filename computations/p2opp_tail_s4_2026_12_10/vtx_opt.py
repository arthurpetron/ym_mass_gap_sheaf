
import sys; sys.path.insert(0, '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10')
import numpy as np, json, time
from scipy.optimize import minimize
from vtx_common import *
U,Wt = quad(24,24,48)
c0 = np.array([1.,0,0,0]); x0 = U@c0
k0 = kser(x0,0,SM)
mode = sys.argv[1]; S = int(sys.argv[2]); nstart = int(sys.argv[3])
kg0 = kser(x0,S+1,SM)
def unpack(p):
    C = p.reshape(3,4); return C/np.linalg.norm(C,axis=1)[:,None]
def ratio(p):
    C = unpack(p)
    if mode=='g1':
        f = np.prod([kser(U@c,0,SM) for c in C],0)
        return np.sum(Wt*kg0*f)/np.sum(Wt*k0*f)
    else:   # g2: k_> at c0 and C[0]
        f = np.prod([kser(U@c,0,SM) for c in C[1:]],0)
        x1 = U@C[0]
        return np.sum(Wt*kg0*kser(x1,S+1,SM)*f)/np.sum(Wt*k0*kser(x1,0,SM)*f)
rng = np.random.default_rng(S*7+len(mode))
best=[]; t=time.time()
starts=[]
for i in range(nstart):
    p = rng.normal(size=12)
    if i%3==0: p = (-np.tile(c0,3)+0.3*rng.normal(size=12))
    starts.append(p)
for sgn in (1,-1):
    for p in starts:
        r = minimize(lambda q: -sgn*ratio(q), p, method='Nelder-Mead', options=dict(maxiter=1500, xatol=1e-6, fatol=1e-12))
        best.append((sgn*(-r.fun), r.x))
best.sort(key=lambda z:-abs(z[0]))
b = best[0]; C = unpack(b[1])
print(mode,'S',S,'sup|ratio|',abs(b[0]),'signed',b[0],'time',time.time()-t)
print(' centres <c_i,c0>:', np.round(C@c0,5), ' pairwise:', np.round(C@C.T,5).tolist())
print(' top5', [round(z[0],7) for z in best[:5]])
json.dump(dict(mode=mode,S=S,sup=abs(b[0]),signed=b[0],C=C.tolist()), open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/vtx_opt_%s_S%d.json'%(mode,S),'w'))
