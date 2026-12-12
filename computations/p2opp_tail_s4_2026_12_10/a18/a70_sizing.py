"""A70 Goal 2 sizing only (pure arithmetic, not a certificate): crude Cauchy tail + aliasing contribution to sup_{|z0|,|z1|<=0.01} ||d0^2 G'_poly(p_c+z)||
for an anisotropic N0 x N1 polydisc DFT at radii r0 = r1 = r, using the A68 p1 2D bound M_R^2D = 241.144, R2 = 0.08189 as a stand-in for p_c (to be recomputed at p_c).
tail = M/R^2 sum_{a>=N0 or b>=N1, a>=2} a(a-1) x^(a-2) x^b (x = d/R);  alias = M kappa sum_{2<=a<N0, b<N1} a(a-1) d^(a-2+b) R^-(a+b), kappa = 1/((1-rho^N0)(1-rho^N1)) - 1.
Conjugation pairing Z(p_c + conj z) = Z(p_c + z)^dagger: N0 N1 / 2 + 2 distinct points.  -> a70_sizing.json"""

import math, json
M=241.144; R=0.08189; d=0.01; res=[]
def tail(N0,N1,x):
    s=0.0
    for a in range(2,400):
        for b in range(0,400):
            if a>=N0 or b>=N1: s+=a*(a-1)*x**(a-2)*x**b
    return s
def alias(N0,N1,r0,r1):
    k=1/((1-(r0/R)**N0)*(1-(r1/R)**N1))-1
    s=sum(a*(a-1)*d**(a-2)*d**b*R**-(a+b) for a in range(2,N0) for b in range(N1))
    return k*s
x=d/R
for N0 in (12,13,14,15,16):
  for N1 in (9,10,11,12):
    best=None
    for r in [0.0105+0.0005*i for i in range(10)]:
      t=M/R**2*tail(N0,N1,x); al=M*alias(N0,N1,r,r); tot=t+al
      if best is None or tot<best[0]: best=(tot,r,t,al)
    P=(N0*N1)//2+2
    res.append((N0,N1,P,best))
json.dump([dict(N0=z[0],N1=z[1],points=z[2],crude=z[3][0],r=z[3][1],tail=z[3][2],alias=z[3][3]) for z in res], open(__file__.replace('.py','.json'),'w'), indent=1)
for z in res:
  if z[3][0]<1e-3: print(z[0],z[1],'pts',z[2],'crude=%.2e r=%.4f tail=%.2e alias=%.2e'%z[3])
