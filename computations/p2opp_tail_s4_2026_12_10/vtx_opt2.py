
import sys; sys.path.insert(0, '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10')
import numpy as np, json, time, resource
from scipy.optimize import minimize
from vtx_common import *
U,Wt = quad(24,24,48)
c0 = np.array([1.,0,0,0]); x0 = U@c0; k0 = kser(x0,0,SM)
S = int(sys.argv[1]); nstart = int(sys.argv[2]); seed = int(sys.argv[3])
kg0 = kser(x0,S+1,SM)
def unpack(p):
    C = p.reshape(3,4); return C/np.linalg.norm(C,axis=1)[:,None]
def ratio(p):
    C = unpack(p); f = np.prod([kser(U@c,0,SM) for c in C],0)
    return np.sum(Wt*kg0*f)/np.sum(Wt*k0*f)
rng = np.random.default_rng(seed)
def rnd(): v = rng.normal(size=4); return v/np.linalg.norm(v)
starts=[]
for i in range(nstart):
    t = i % 5
    if t==0: C = [rnd() for _ in range(3)]                       # uniform
    elif t==1: a = rnd(); C = [a+0.2*rnd() for _ in range(3)]       # clustered anywhere
    elif t==2: a = rnd(); C = [a, a+0.05*rnd(), rnd()]              # pair + free
    elif t==3: C = [-c0 + 0.6*rnd() for _ in range(3)]              # loose cluster near antipode
    else: a = rnd(); C = [a, -a + 0.3*rnd(), rnd()]                 # spread
    starts.append(np.concatenate(C))
vals=[]; t=time.time()
for p in starts:
    for sgn in (1,-1):
        r = minimize(lambda q: -sgn*ratio(q), p, method='Nelder-Mead', options=dict(maxiter=2500, xatol=1e-7, fatol=1e-13))
        vals.append(float(sgn*(-r.fun)))
vals = np.array(vals); i = np.argmax(np.abs(vals))
print('S',S,'seed',seed,'nstart',nstart,'max|ratio| =',abs(vals[i]),'positive max',vals.max(),'negative min',vals.min(),'time',round(time.time()-t),'s','maxrss MiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024)
print('sorted |vals| top10', np.sort(np.abs(vals))[::-1][:10])
json.dump(dict(S=S,seed=seed,nstart=nstart,maxabs=float(abs(vals[i])),posmax=float(vals.max()),negmin=float(vals.min()),all=vals.tolist()), open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/vtx_opt2_S%d_seed%d.json'%(S,seed),'w'))
