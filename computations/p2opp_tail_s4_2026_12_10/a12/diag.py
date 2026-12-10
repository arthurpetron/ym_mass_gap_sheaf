import sys,os,json; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); sys.argv=['x','ex9149','0.9149','0']
exec(open(os.path.join(D,'bb3d.py')).read().split('t0 = time.time()')[0])
from common11 import haar
q=haar(np.random.default_rng(2),3)
for x in q:
  for r in [0.15,0.25,0.35]:
    LB,_,_=bound([(x[i],r,1.0) for i in range(3)]); print(r, round(LB,3), {k:round(v,4) for k,v in DBG.items()})
