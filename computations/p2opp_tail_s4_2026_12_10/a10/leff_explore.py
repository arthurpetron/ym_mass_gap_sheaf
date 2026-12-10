
import numpy as np
w=0.779
th=np.linspace(0,np.pi,400001); x=np.cos(th)
def ks(x):
    U=[np.ones_like(x),2*x]
    for s in range(2,40): U.append(2*x*U[-1]-U[-2])
    return sum((s+1)*w**(s*(s+2))*U[s] for s in range(40))
k=ks(x); kpi=ks(-x); dk=np.gradient(k,th); s2=np.sin(th)**2
for n in [0,1,2,3]:
    P=kpi**n
    print(n,'antipodal^n',np.trapezoid(np.abs(dk)*P*s2,th)/np.trapezoid(k*P*s2,th))
# fine Gaussian-at-pi scan
for kap in [5.00616,4.1718,3.75462,3.33744]:
    best=0
    for v in np.linspace(0.01,kap,400):
        for c in [np.pi, np.pi-0.2,np.pi-0.4]:
            P=np.exp(-v*(th-c)**2/2)+np.exp(-v*(th+c)**2/2)+np.exp(-v*(th-(2*np.pi-c))**2/2)
            r=np.trapezoid(np.abs(dk)*P*s2,th)/np.trapezoid(k*P*s2,th)
            if r>best: best=r;arg=(v,c)
    print(kap,best,arg)
