"""Independent check of z2_ladder.py: full link basis with explicit gauge projector."""
import sys, math, numpy as np
from z2_ladder import box, gaps
def brute(dims, beta):
    sites, links, plaqs = box(dims); L=len(links); dim=1<<L
    idx=np.arange(dim)
    bits=((idx[:,None]>>np.arange(L))&1)
    s=1-2*bits
    E=sum(np.prod(s[:,p],axis=1) for p in plaqs)
    D=np.diag(np.exp(0.5*beta*(E-len(plaqs))))
    t=math.exp(-2*beta)
    K=np.eye(dim)
    for l in range(L):
        X=np.zeros((dim,dim)); X[idx, idx^(1<<l)]=1
        K=K@(np.eye(dim)+t*X)
    P=np.eye(dim)
    for v in range(len(sites)):
        m=0
        for i,(a,b,_,_) in enumerate(links):
            if a==v or b==v: m|=1<<i
        G=np.zeros((dim,dim)); G[idx, idx^m]=1
        P=P@(np.eye(dim)+G)/2
    T=P@D@K@D@P
    ev=np.sort(np.linalg.eigvalsh((T+T.T)/2))[::-1]
    return ev[1]/ev[0]
for dims in [(1,1),(2,1),(1,1,1)][: (3 if len(sys.argv)<2 else int(sys.argv[1]))]:
    for b in (0.4,0.9):
        print(dims,b,brute(dims,b),gaps(dims,b)[1])
