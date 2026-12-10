
import numpy as np
w=0.779; SM=30
N=20000; th=(np.arange(N)+0.5)*np.pi/N; dm=(2/np.pi)*np.sin(th)**2*np.pi/N
def ch(n): return np.sin((n+1)*th)/np.sin(th)
a=np.array([(n+1)*w**(n*(n+2)) for n in range(SM+1)])
k=sum(a[n]*ch(n) for n in range(SM+1))
for S in (3,4):
  for xs in (1,-1):
    kg=sum(a[n]*xs**n*ch(n) for n in range(S+1,SM+1)); kx=sum(a[n]*xs**n*ch(n) for n in range(SM+1))
    # vertex block: k_>(x^-1 u) times 3 full kernels at e
    Rv=np.sum(kg*k**3*dm)/np.sum(kx*k**3*dm)
    def pair(f1,f2): return sum(a[n]*np.sum(f1*ch(n)*dm)*np.sum(f2*ch(n)*dm)/(n+1) for n in range(SM+1))
    Rp=pair(kg*k**2,kg*k**2)/pair(kx*k**2,kx*k**2)
    R1=pair(kg*k**2,kx*k**2)/pair(kx*k**2,kx*k**2)
    print('S',S,'x=%+de'%xs,'vertex R_v=%.4e  pair(both k_>) R_pp=%.4e  pair(one k_>) R_p1=%.4e  R_v^2=%.4e'%(Rv,Rp,R1,Rv**2))
