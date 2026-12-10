import sys,os; sys.argv=['x','ex9149','0.9149','0']; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
exec(open(os.path.join(D,'bb3.py')).read().split('t0 = time.time()')[0])
from common11 import haar
q=haar(np.random.default_rng(2),4); import time
for x in q:
  for r in [0.05,0.1,0.2,0.3,0.4,0.6]:
    t=time.time(); LB,p0,sc=bound([(x[i],r,1.0) for i in range(3)])
    # true min sample
    T=np.random.default_rng(0).normal(size=(400,3,3)); T*= (r*np.random.default_rng(1).random((400,3,1))**(1/3))/np.linalg.norm(T,axis=2,keepdims=True)
    QQ=qmul(x[None],qexp(T)); u=U(Xt,QQ); pt=C-(np.sum(abs(u[:,1:])**2,1)+tail)/abs(u[:,0])**2
    print(f'r={r} p0={p0:.4g} LB={LB:.4g} sampled_min={pt.min():.4g} secs={time.time()-t:.3f}')
