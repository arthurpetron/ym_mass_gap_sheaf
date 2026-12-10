"""A12: sampled sup over x of per-link |grad log u0| (S=2 ex, psi=0 slice; Perron u0). NUMERIC."""
import sys,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common11 import *
Xt,tail=load('ex9149'); Ub=lambda Q: np.concatenate([U(Xt,Q[j:j+200])[:,0] for j in range(0,len(Q),200)]); q=haar(np.random.default_rng(3),3000); eps=1e-5; E=np.eye(9)
g=np.zeros((len(q),9))
for i in range(9):
  qp=qmul(q,qexp(np.broadcast_to((eps*E[i]).reshape(3,3),(len(q),3,3)))); qm=qmul(q,qexp(np.broadcast_to((-eps*E[i]).reshape(3,3),(len(q),3,3))))
  g[:,i]=(np.log(Ub(qp).real)-np.log(Ub(qm).real))/(2*eps)
gl=np.sqrt((g.reshape(-1,3,3)**2).sum(2)); out=dict(max_link=float(gl.max()),q99=float(np.quantile(gl,.99)),median=float(np.median(gl)),res=res('lipu0'))
print(json.dumps(out)); json.dump(out,open('lipu0.json','w'))
