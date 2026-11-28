# Heuristic U(1) contrast: MK b=2, d=4 for U(1) heat-kernel/Villain-like weight c_n = q^{n^2}, matched by c_1/c_0 = q = u.
# chi_m chi_n = chi_{m+n}; bond moving f->f^4; decimation c_n/c_0 -> (c_n/c_0)^4.  Truncation |n|<=N.
import sys
N=40
def mul(a,b):
    c={}
    for m,x in a.items():
        for n,y in b.items():
            k=m+n
            if abs(k)<=N: c[k]=c.get(k,0.0)+x*y
    return c
def step(a,d=4):
    r={0:1.0}
    for _ in range(2**(d-2)): r=mul(r,a)
    c0=r[0]; return {n:(v/c0)**4 for n,v in r.items()}
def hk(q): return {n:q**(n*n) for n in range(-N,N+1)}
for d in (3,4):
  for q in [0.125,0.2235,0.30,0.35,0.40,0.4727,0.55]:
    a=hk(q); seq=[]
    for k in range(7):
        seq.append(a[1]/a[0]); a=step(a,d)
    print(f"U(1) d={d} q0={q:.4f}: "+" ".join(f"{x:.3f}" for x in seq))
