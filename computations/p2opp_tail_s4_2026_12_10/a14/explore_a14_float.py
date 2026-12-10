"""A14 ad hoc float exploration as run (NOT rigorous; paths under /tmp). Produced: beta* table, b=0 class sup, the 13- then 25-knot b(theta) search
(Nelder-Mead then Powell) whose result is bknots25.json, and the twist (first-moment) float estimate. Not needed to re-check the arb certificates."""
# ---- part 1 (beta*, class sup b=0) ----

import numpy as np
w=0.779
def kser(x,S):
    U0=np.ones_like(x);U1=2*x;K=U0+2*w**3*U1;D0=np.zeros_like(x);D1=2*np.ones_like(x);Kx=2*w**3*D1;E0=np.zeros_like(x);E1=np.zeros_like(x);Kxx=np.zeros_like(x)
    for s in range(2,S+1):
        U2=2*x*U1-U0;D2=2*U1+2*x*D1-D0;E2=4*D1+2*x*E1-E0;c=(s+1)*w**(s*(s+2));K=K+c*U2;Kx=Kx+c*D2;Kxx=Kxx+c*E2;U0,U1,D0,D1,E0,E1=U1,U2,D1,D2,E1,E2
    return K,Kx,Kxx
th=(np.arange(200000)+0.5)*np.pi/200000;x=np.cos(th)
def kap(S):
    K,Kx,Kxx=kser(x,S);r=Kx/K;sn2=1-x*x
    rad=-x*r+sn2*(Kxx/K-r*r);tan=-x*r
    return max((-rad).max(),(-tan).max())
k4=kap(4);k30=kap(30);print('kappa4',k4,'kappa1',k30)
L4=3.3909;L=3.3010;kt=k4+2*1.66872;G0=L4+2*L;print('kappa_tot',kt,'G0',G0)
s=(np.arange(4000)+0.5)*np.pi/2/4000
def bstar(kp,G):
    lb=np.where(kp*s<G, kp*s*s/2, G*G/(2*kp)+G*(s-G/kp)) if kp>0 else G*s
    wt=np.exp(-lb)*np.sin(s);return (np.cos(s)**2*wt).sum()/wt.sum()
NT=2000;tt=(np.arange(NT)+0.5)*np.pi/NT;K4,K4x,_=kser(np.cos(tt),4);l=-np.sin(tt)*K4x/K4
kp=np.sin(tt)**2*kt+np.sin(tt)*np.abs(np.cos(tt))*G0; G=np.sin(tt)*G0
B=np.array([bstar(a,b) for a,b in zip(kp,G)])
f=l**2*B; i=f.argmax(); print('sup l sqrt beta*',np.sqrt(f.max()),'at',tt[i],'beta*',B[i],'kp',kp[i],'G',G[i])
# variants: only lipschitz, only hess
# class sup over C'(kt), b=0 envelope, weight W=k4 sin^2; f
W=K4*np.sin(tt)**2;h=np.pi/NT
def cert(lam,f):
    a=0.0
    for j in range(NT-1,-1,-1):
        M=(lam-f[j])*W[j];P1=-kt*(j+1)*h;P2=kt*(np.pi-j*h)
        sup=max(-a*P1,-a*P2)-M
        a=a-h*sup
    return a
def classsup(f):
    lo,hi=0,20
    for _ in range(50):
        m=(lo+hi)/2
        if cert(m,f)>=0: hi=m
        else: lo=m
    return np.sqrt(hi)
print('class sup radial (l^2)',classsup(l**2))
print('class sup with beta*',classsup(f))
np.save('/tmp/a14_B.npy',B)

# ---- part 2/3 (b-knot search; run as separate processes) ----
# 
# import numpy as np, time
# from scipy.optimize import minimize
# w=0.779
# def kser(x,S):
#     U0=np.ones_like(x);U1=2*x;K=U0+2*w**3*U1;D0=np.zeros_like(x);D1=2*np.ones_like(x);Kx=2*w**3*D1
#     for s in range(2,S+1):
#         U2=2*x*U1-U0;D2=2*U1+2*x*D1-D0;c=(s+1)*w**(s*(s+2));K=K+c*U2;Kx=Kx+c*D2;U0,U1,D0,D1=U1,U2,D1,D2
#     return K,Kx
# NT=2000;tt=(np.arange(NT)+0.5)*np.pi/NT;h=np.pi/NT
# K4,K4x=kser(np.cos(tt),4);l=-np.sin(tt)*K4x/K4
# B=np.load('/tmp/a14_B.npy');kt=4.99444
# W=K4*np.sin(tt)**2
# def cert(lam,f,bk):
#     # b piecewise linear on knots over [0,pi]
#     kn=np.linspace(0,np.pi,len(bk)); bk=np.abs(bk)
#     edges=np.arange(NT+1)*h; bv=np.interp(edges,kn,bk)
#     a=0.0
#     for j in range(NT-1,-1,-1):
#         M=(lam-f[j])*W[j];P1=-kt*(j+1)*h;P2=kt*(np.pi-j*h)
#         bb=0.5*(bv[j]+bv[j+1]);bp=(bv[j+1]-bv[j])/h;Lc=a+bp;C=M-kt*bb
#         cand=[bb*P1*P1+Lc*P1+C,bb*P2*P2+Lc*P2+C]
#         if bb>0:
#             v=-Lc/(2*bb)
#             if P1<=v<=P2: cand.append(C-Lc*Lc/(4*bb))
#         a=a+h*min(cand)
#     return a
# def run(f,name,nk=13):
#     best=None
#     lo,hi=4.0,np.sqrt(f.max())**2+0.01
#     bk=np.zeros(nk)
#     # first b=0 value
#     l0,h0=0,20
#     for _ in range(40):
#         m=(l0+h0)/2
#         if cert(m,f,bk)>=0: h0=m
#         else: l0=m
#     print(name,'b=0',np.sqrt(h0),flush=True)
#     lam=h0
#     for it in range(12):
#         lam2=lam*0.97
#         r=minimize(lambda z:-cert(lam2,f,z),bk,method='Nelder-Mead',options=dict(maxiter=1500,xatol=1e-5,fatol=1e-9))
#         if -r.fun>=0: lam=lam2;bk=r.x;print(name,'ok',np.sqrt(lam),flush=True)
#         else:
#             # try smaller step
#             lam3=lam*0.99
#             r=minimize(lambda z:-cert(lam3,f,z),bk,method='Nelder-Mead',options=dict(maxiter=1500))
#             if -r.fun>=0: lam=lam3;bk=r.x;print(name,'ok',np.sqrt(lam),flush=True)
#             else: break
#     print(name,'final',np.sqrt(lam),list(np.abs(bk)))
#     np.save('/tmp/a14_bk_'+name+'.npy',np.abs(bk))
# 
# ---- part 4 (twist directional, float) ----
# 
# import numpy as np
# w=0.779
# def kser(x,S):
#     U0=np.ones_like(x);U1=2*x;K=U0+2*w**3*U1;D0=np.zeros_like(x);D1=2*np.ones_like(x);Kx=2*w**3*D1
#     for s in range(2,S+1):
#         U2=2*x*U1-U0;D2=2*U1+2*x*D1-D0;c=(s+1)*w**(s*(s+2));K=K+c*U2;Kx=Kx+c*D2;U0,U1,D0,D1=U1,U2,D1,D2
#     return K,Kx
# NT=2000;tt=(np.arange(NT)+0.5)*np.pi/NT;h=np.pi/NT
# K,Kx=kser(np.cos(tt),30);l=np.abs(np.sin(tt)*Kx/K)
# k1=1.66872;L=3.3010
# ss=(np.arange(4000)+0.5)*np.pi/2/4000
# def bst(kp,G,p):
#     lb=np.where(kp*ss<G,kp*ss*ss/2,G*G/(2*kp)+G*(ss-G/kp));wt=np.exp(-lb)*np.sin(ss);return (np.cos(ss)**p*wt).sum()/wt.sum()
# W=K*np.sin(tt)**2
# def cert(lam,f,kt):
#     a=0.0
#     for j in range(NT-1,-1,-1):
#         M=(lam-f[j])*W[j];P1=-kt*(j+1)*h;P2=kt*(np.pi-j*h)
#         a=a+h*min(a*P1+M,a*P2+M)
#     return a
# def cs(f,kt):
#     lo,hi=0,10
#     for _ in range(45):
#         m=(lo+hi)/2
#         if cert(m,f,kt)>=0: hi=m
#         else: lo=m
#     return hi
# for KM,nf in ((2.5,3),(3.0,3)):
#     kt=KM*k1;G0=nf*L
#     B1=np.array([bst(np.sin(t)**2*kt+np.sin(t)*abs(np.cos(t))*G0,np.sin(t)*G0,1) for t in tt])
#     print(KM,'radial b=0',cs(l,kt),'directional b=0',cs(l*B1,kt),'sup',(l*B1).max())
# 