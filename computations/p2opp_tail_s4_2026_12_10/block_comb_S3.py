
import itertools, json, sys, time, resource
from math import prod
L=4; T=8
steps=[(a,i) for a in range(L) for i in range(1,T+1)]
def ends(s):
    a,i=s; return [v for v in [(a,i-1),(a,i)] if 1<=v[1]<=T-1]
def inc(v):
    a,i=v; return [(a,i),(a,i+1)]
def adj(v,u):
    return (v[1]==u[1] and (v[0]-u[0])%L in (1,L-1)) or (v[0]==u[0] and abs(v[1]-u[1])==1)
def blocks_for(s,A,C):
    a,i=s; out=[]
    for v in ends(s):
        o=[t for t in inc(v) if t!=s][0]
        if o not in A: out.append((C['v'],frozenset([v]),frozenset([s])))
        elif 'v2' in C: out.append((C['v2'],frozenset([v]),frozenset([s,o])))
    if 2<=i<=T-1:
        out.append((C['e'],frozenset(ends(s)),frozenset([s])))
    if i in (1,T):
        j=1 if i==1 else T-1; jj=2 if i==1 else T-2
        out.append((C['end2'],frozenset([(a,j),(a,jj),((a-1)%L,j),((a+1)%L,j)]),frozenset([s])))
        for n,key in ((2,'pair'),(3,'chain3')):
            if key in C:
                for st in range(n):
                    links=[(a-st+q)%L for q in range(n)]
                    out.append((C[key],frozenset((b,j) for b in links),frozenset((b,i) for b in links)))
    return out
def valid(blk,A):
    c,V,cov=blk
    if not cov<=A: return False
    for v in V:
        for t in inc(v):
            if t in A and t not in cov: return False
    return True
def mincost(A,C):
    A=frozenset(A); best=[C['eps']**len(A)]
    order=sorted(A)
    def rec(idx,covered,used,cost):
        while idx<len(order) and order[idx] in covered: idx+=1
        if idx==len(order):
            best[0]=min(best[0],cost); return
        s=order[idx]
        for blk in blocks_for(s,A,C):
            c,V,cov=blk
            if cov & covered or not valid(blk,A): continue
            if any(v==u or adj(v,u) for v in V for u in used): continue
            rec(idx+1,covered|cov,used|V,cost*c)
        rec(idx+1,covered|{s},used,cost*C['eps'])
    rec(0,frozenset(),frozenset(),1.0)
    return best[0]
SETS={
 'rigorous_A4types': dict(v=0.103,v2=1.0,e=0.0066,end2=0.0365,eps=6.657),
 'numeric_A4types': dict(v=0.0990,v2=7.99e-3,e=3.857e-3,end2=0.0212,eps=6.657),
 'numeric_with_pair_chain3': dict(v=0.0990,v2=7.99e-3,e=3.857e-3,end2=0.0212,eps=6.657,pair=4.77e-3,chain3=1.69e-4),
 'rigorous_plus_hyp_pair': dict(v=0.103,v2=1.0,e=0.0066,end2=0.0365,eps=6.657,pair=4.77e-3,chain3=1.69e-4),
}
NMAX=int(sys.argv[1]); res={}
for name,C in SETS.items():
    orders=[]; top=[]
    for n in range(1,NMAX+1):
        tot=0.0
        for A in itertools.combinations(steps,n):
            c=mincost(A,C); tot+=c
            if n<=2: top.append((c,A))
        orders.append(tot)
    top.sort(reverse=True)
    res[name]={'order_sums':orders,'partial_E':sum(orders),'top':[(c,[list(s) for s in A]) for c,A in top[:4]]}
    print(name,' '.join('%.4g'%o for o in orders),' partial=%.4g'%sum(orders),' top:',[('%.3g'%c,A) for c,A in top[:3]],flush=True)
res['cpu_s']=time.process_time(); res['maxrss_MiB']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
json.dump(res,open('block_comb_S3.json','w'),indent=1)
print('cpu %.0fs rss %.0fMiB'%(res['cpu_s'],res['maxrss_MiB']))
