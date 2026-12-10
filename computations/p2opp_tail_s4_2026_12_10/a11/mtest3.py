import sys,os; sys.argv=['x','ex9149','0.9149','0']; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
src=open(os.path.join(D,'bb2.py')).read().split('t0 = time.time()')[0]
src=src.replace("    LB = p0 - Gn @ rs + min(0.0, lmin) * r2 - C * err[0] - err[1:].sum()\n","    global DBG; DBG=dict(first=float(Gn@rs), hq=float(min(0,lmin)*r2), rho=float(C*(2*(abs(a[0])+Lk[0]+Qn[0])*rho_k[0]+rho_k[0]**2)+np.sum(2*(np.abs(a[1:])+Lk[1:]+Qn[1:])*rho_k[1:]+rho_k[1:]**2)), lq=float(C*(2*Lk[0]*Qn[0]+Qn[0]**2)+np.sum(2*Lk[1:]*Qn[1:]+Qn[1:]**2)), Lk0=float(Lk[0]),Qn0=float(Qn[0]),rho0=float(rho_k[0]), a0=float(abs(a[0])), sumL=float(np.sum(Lk[1:]**2)), sumQ=float(np.sum(Qn[1:])), sumrho=float(np.sum(rho_k[1:])))\n    LB = p0 - Gn @ rs + min(0.0, lmin) * r2 - C * err[0] - err[1:].sum()\n")
exec(src)
from common11 import haar
q=haar(np.random.default_rng(2),2)
for x in q:
  for r in [0.1,0.2]:
    LB,p0,sc=bound([(x[i],r,1.0) for i in range(3)]); print(r,round(p0,4),round(LB,4),{k:round(v,4) for k,v in DBG.items()})
