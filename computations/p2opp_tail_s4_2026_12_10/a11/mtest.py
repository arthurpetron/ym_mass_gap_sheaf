import sys,os; sys.argv=['x','ex9149','0.9149','0']; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'bb2.py')).read().split('t0 = time.time()')[0])
print('M(u0)',M0c,'M(u>=1)',M1c)
from common11 import haar, hval
q=haar(np.random.default_rng(2),5)
for x in q:
  L=[(x[i],0.0,1.0) for i in range(3)]; LB,p0,sc=bound(L); print('r=0 LB',LB,'p0',p0, 'h', hval(Xt,tail,x[None])[0])
# Taylor check: compare 2nd-order model vs true p at small t
c=q[0]; T=np.random.default_rng(1).normal(size=9)*1e-2
def ptrue(t):
  qq=qmul(c[None],qexp(t.reshape(1,3,3))); u=U(Xt,qq)[0]; return C*abs(u[0])**2-np.sum(abs(u[1:])**2)-tail
for scale in [1,0.5,0.25]:
  t=T*scale; print(scale, ptrue(t), ptrue(np.zeros(9)))
