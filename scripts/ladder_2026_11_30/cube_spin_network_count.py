"""Feasibility count for a certified W=1 (cube graph) spin-network truncation:
number of admissible trivalent spin networks on the cube with total K-exponent
sum_e s_e(s_e+2) <= C (K-weight w^C), and the tail weight needed versus ||M||_inf."""
import itertools, math
w=0.779
V=list(itertools.product([0,1],repeat=3))
E=[(a,b) for a in V for b in V if a<b and sum(x!=y for x,y in zip(a,b))==1]
inc={v:[i for i,e in enumerate(E) if v in e] for v in V}
c4=lambda s:s*(s+2)
def ok(v,s):
    a,b,c=[s[i] for i in inc[v]]
    return (a+b+c)%2==0 and a<=b+c and b<=a+c and c<=a+b
def count(C,smax=7):
    n=0; s=[0]*12
    done_at={}  # vertex is checkable once all its edges assigned
    for v in V: done_at.setdefault(max(inc[v]),[]).append(v)
    def rec(i,tot):
        nonlocal n
        if i==12: n+=1; return
        for x in range(smax+1):
            t=tot+c4(x)
            if t>C: break
            s[i]=x
            if all(ok(v,s) for v in done_at.get(i,[])): rec(i+1,t)
        s[i]=0
    rec(0,0); return n
fs=lambda th:sum((s+1)*w**c4(s)*math.sin((s+1)*th)/math.sin(th) for s in range(60))
f1=sum((s+1)**2*w**c4(s) for s in range(60))
print("f(1)=%.5f  ||M||_inf=f(1)^6=%.1f"%(f1,f1**6))
for C in (12,24,36,46,55):
    print("C=%d  w^C=%.3e  w^C*||M||=%.3e  #networks=%d"%(C,w**C,w**C*f1**6,count(C)),flush=True)
