
import numpy as np
w=0.779; SM=30; S=3
N=20000; th=(np.arange(N)+0.5)*np.pi/N; dm=(2/np.pi)*np.sin(th)**2*np.pi/N
X=np.array([np.sin((n+1)*th)/np.sin(th) for n in range(SM+1)])
a=np.array([(n+1)*w**(n*(n+2)) for n in range(SM+1)])
k=a@X
def conv(f): # K * f for class f: coefficients fhat_n=int f chi_n ; (k*f) = sum a_n fhat_n/(n+1) chi_n
    fh=X@(f*dm); return (a*fh/(np.arange(SM+1)+1))@X
for xs in (1,-1):
    sg=np.array([xs**n for n in range(SM+1)])
    kg=(a*sg*(np.arange(SM+1)>S))@X; kx=(a*sg)@X
    def chain3(fa,fb,fc): return np.sum(fa*conv(fb*conv(fc))*dm)
    R3=chain3(kg*k**2,kg*k,kg*k**2)/chain3(kx*k**2,kx*k,kx*k**2)
    g2=np.sum(kg**2*k**2*dm)/np.sum(kx**2*k**2*dm)
    print('x=%+de'%xs,'chain3 (all k_>) %.4e   vertex gamma2 (x=y) %.4e'%(R3,g2))
