# Heuristic (NOT a bound): Migdal-Kadanoff b=2 flow of the SU(2) heat-kernel plaquette weight in character space.
# f = sum_s a_s chi_s (s = 2j).  chi_a chi_b = sum_{c=|a-b|,|a-b|+2..a+b} chi_c.  Normalised beta_s = a_s/((s+1) a_0).
# MK step in d dims: bond moving f -> f^(b^(d-2)) (pointwise power, CG fusion), then 2D decimation beta_s -> beta_s^(b^2).
# Exact Fractions with truncation s<=S; tail of the initial weight < 1e-40 for S=24 at w<=0.78.
from fractions import Fraction as F
import sys, time
S=int(sys.argv[1]) if len(sys.argv)>1 else 16
def mul(a,b):
    c=[F(0)]*(S+1)
    for i,ai in enumerate(a):
        if ai==0: continue
        for j,bj in enumerate(b):
            if bj==0: continue
            for k in range(abs(i-j),min(i+j,S)+1,2): c[k]+=ai*bj
    return c
def power(a,n):
    r=[F(1)]+[F(0)]*S
    for _ in range(n): r=mul(r,a)
    return r
def mk_step(a,d,b=2):
    a=power(a,b**(d-2))
    beta=[a[s]/((s+1)*a[0]) for s in range(S+1)]
    beta=[x**(b*b) for x in beta]
    return [beta[s]*(s+1) for s in range(S+1)]   # renormalise a_0=1
def hk(w): return [F(s+1)*w**(s*(s+2)) for s in range(S+1)]
def rnd(x,den=10**12): return F(round(x*den),den)   # keep Fractions small (heuristic only)
windows=[("TV-Dob w<=0.2418",F(1414,100000)),("KP 2u<1/(e*12)",F(1533,100000)),("W1 cert w<=7/20",F(429,10000))]
for d in (3,4):
    print(f"--- d={d} (bond-move power {2**(d-2)}, then beta^4) ---")
    for name,w in [("7/20",F(7,20)),("1/2",F(1,2)),("0.606841",F(606841,10**6)),("0.779",F(779,1000))]:
        a=hk(w); line=[]
        for k in range(5):
            u=a[1]/(2*a[0]); t=sum(a[s]*(s+1) for s in range(1,S+1,2))/sum(a[s]*(s+1) for s in range(0,S+1,2))
            line.append(f"k={k}: u={float(u):.3e} weff={float(u)**(1/3):.3f}")
            a=[rnd(x) for x in mk_step(a,d)]
        print(f"w0={name:9s} "+" | ".join(line))
