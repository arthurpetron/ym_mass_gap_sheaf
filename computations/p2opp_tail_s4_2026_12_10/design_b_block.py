
import numpy as np, sys, json, time, resource
from scipy.optimize import minimize
w=0.779; SM=30; k1=1.66872
def kfun(th, lo=0):
    s=np.arange(lo,SM+1)[:,None]; c=(s+1)*w**(s*(s+2)); return np.sum(c*np.sin((s+1)*th)/np.sin(th),0)
N=int(sys.argv[6]) if len(sys.argv)>6 else 2048; h=np.pi/N
e=np.linspace(0,np.pi,N+1); th=(e[1:]+e[:-1])/2; s2=np.sin(th)**2
S=int(sys.argv[1]); km=float(sys.argv[2]); sgn=int(sys.argv[3]); kap=km*k1
k=kfun(th); kg=kfun(th,S+1)
P1=-kap*e[:-1]; P2=kap*(np.pi-e[1:])
NK=16
def a0(gam, bk):
    bk=np.abs(bk); bn=np.interp(e, np.linspace(0,np.pi,NK+1), bk)
    bb=(bn[1:]+bn[:-1])/2; bp=(bn[1:]-bn[:-1])/h
    M=(gam*k+sgn*kg)*s2; C=M-kap*bb
    a=0.0
    for i in range(N-1,-1,-1):
        L=a+bp[i]; b=bb[i]
        m=min(b*P1[i]**2+L*P1[i]+C[i], b*P2[i]**2+L*P2[i]+C[i])
        if b>0:
            v=-L/(2*b)
            if P1[i]<v<P2[i]: m=min(m, C[i]-L*L/(4*b))
        a=a+h*m
    return a
def best(gam, x0):
    r=minimize(lambda x: -a0(gam,x)/gam, x0, method='Powell', options={'maxfev':3000,'xtol':1e-7,'ftol':1e-9})
    return -r.fun, np.abs(r.x)
lo=float(sys.argv[4]); hi=float(sys.argv[5])
x=np.full(NK+1, hi/10); t=time.time()
for it in range(int(sys.argv[7]) if len(sys.argv)>7 else 9):
    g=(lo+hi)/2
    cands=[best(g,x0) for x0 in (x, np.zeros(NK+1)+1e-12, np.full(NK+1, hi/100), np.full(NK+1, hi/1000))]
    v,xx=max(cands, key=lambda t: t[0])
    if v>0: hi=g; x=xx
    else: lo=g
    print(S,km,sgn,'gam %.5e a0/gam %.3e'%(g,v),flush=True)
print('RESULT',S,km,sgn,'gamma_float_design <= %.5e'%hi,'knots',' '.join('%.3g'%b for b in x), 'cpu %.0fs rss %dMiB'%(time.process_time(), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024))
