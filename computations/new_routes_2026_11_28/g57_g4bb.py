# §57 copy of g4_bb.py: identical except the closed-form-grid assert is replaced by a note (the bound only ever used the verified tables LT).
# §37.2 (g4_bb.py): inactive-G4 tail. Bound 8*sum_{Gamma∋e, n4>=1, |E|>=N} (1/|E|) x'^|E| prod m'(deg) <= 4*sum_{Gamma: v0 has degree 4, |E|>=N} x'^|E| prod m'(deg)
#   (marking a degree-4 vertex: n4>=1 => <= n4, and sum_{Gamma∋e} n4 f/|E| = (1/2) sum_{Gamma: v0 deg 4} f on Z^2).  m' from env G4M.
# §33.2 G1 tail: rigorous bound on 8*sum_{Gamma∋e connected, min deg>=2, |E|>=N} (1/|E|) x'^{|E|} prod_v Lam(deg v)
# by exploration (BFS processing of vertices; each processed vertex decides all its undecided edges) + potential bound:
# completions of a history with unprocessed vertices of determined degree d_v and edge weight z <= u/R(u) sum to <= prod F_{d_v}(u),
#   F1=3u+3u^2 m3+u^3 m4, F2=1+2u m3+u^2 m4, F3=m3+u m4, F4=m4, R=max(F1,F2/F1,F3/F2,F4/F3)   (Lemma 33.2, PROVED-SELF).
# Branch-and-bound: expand a history while its bound > eps.  Outward rounding: all arithmetic on positive floats; final factor (1+1e-6).
import sys, math, time
sys.path.append('steps25')
from rss_guard import guard
N=int(sys.argv[1]); EPS=float(sys.argv[2]); XP=float(sys.argv[3])     # XP = x' (rounded up by caller)
import pickle
TABS=pickle.load(open(sys.argv[4],'rb'))   # [(z, F(d,k))] from g4_pot.py (exactly verified by g4_pot_exact.py)
import os
m=[0.0,0.0]+[float(x)*(1+1e-15) for x in os.environ['G4M'].split(',')]
def Fs(u):
    F1=3*u+3*u*u*m[3]+u**3*m[4]; F2=1+2*u*m[3]+u*u*m[4]; F3=m[3]+u*m[4]; F4=m[4]
    return F1,F2,F3,F4,max(F1,F2/F1,F3/F2,F4/F3)
US=[]
for i in range(1,400):
    u=i*0.001; F1,F2,F3,F4,R=Fs(u); z=u/R*(1-1e-12)
    if z>=XP: US.append((z,(F1,F2,F3,F4)))
if not US: print("note: closed-form Lemma 33.2 grid does not reach XP; bound uses only the exact-rational-verified tables with z >= XP (g4_pot_exact, §37.0)")
LOGX=math.log(XP)
LT=[(z,{s:(math.log(f) if f>0 else -1e300) for s,f in F.items()}) for z,F in TABS if z>=XP]
assert LT
def bound(e,lam,cnt):
    best=float('inf')
    k0=max(0,N-e)
    for z,LF in LT:
        lb=k0*(LOGX-math.log(z))+sum(c*LF[s] for s,c in cnt.items())
        if lb<best: best=lb
    if best<-700: return 0.0
    return 4.0*math.exp(e*LOGX+best)*lam
DIRS=((1,0),(-1,0),(0,1),(0,-1))
def ed(a,b): return (a,b) if a<b else (b,a)
acc=[0.0,0.0]; nodes=[0]; ncomplete=[0]; t0=time.process_time()
def rec(E,decided,P,queue,deg,lam):
    nodes[0]+=1
    if nodes[0]%200000==0: guard('bb'); print("  nodes %d acc %.4e+%.4e  %.0fs"%(nodes[0],acc[0],acc[1],time.process_time()-t0),flush=True)
    e=len(E)
    if not queue:
        ncomplete[0]+=1
        if e>=N: acc[0]+=4.0*XP**e*lam
        return
    cnt={}
    for v in queue:
        k=0
        for dx,dy in DIRS:
            g=ed(v,(v[0]+dx,v[1]+dy))
            if g not in E and g not in decided: k+=1
        st=(deg[v],k); cnt[st]=cnt.get(st,0)+1
    B=bound(e,lam,cnt)
    if B<=EPS: acc[1]+=B; return
    v=queue[0]; rest=queue[1:]; d=deg[v]
    U=[]
    for dx,dy in DIRS:
        w=(v[0]+dx,v[1]+dy); g=ed(v,w)
        if g in E or g in decided: continue
        U.append((w,g))
    n=len(U)
    for mask in range(1<<n):
        S=[U[i] for i in range(n) if mask>>i&1]
        D=d+len(S)
        if D<2: continue
        E2=set(E); dec2=set(decided); deg2=dict(deg); q2=list(rest)
        for i in range(n):
            w,g=U[i]
            if mask>>i&1:
                E2.add(g); deg2[w]=deg2.get(w,0)+1
                if w not in P and w not in deg: q2.append(w)
            else: dec2.add(g)
        deg2[v]=D
        rec(E2,dec2,P|{v},tuple(q2),deg2,lam*m[D])
v0=(0,0); nb=[(1,0),(-1,0),(0,1),(0,-1)]
rec({ed(v0,w) for w in nb},set(),frozenset([v0]),tuple(nb),{v0:4,**{w:1 for w in nb}},m[4])
tot=(acc[0]+acc[1])*(1+1e-6)
print("N=%d eps=%.1e x'=%.8f: nodes %d, complete Gamma (|E|>=N counted) %d, exact part %.6e, bounded part %.6e, TOTAL inactive-G4 tail <= %.6e  [%.0fs, rss %.0f MB]"%(N,EPS,XP,nodes[0],ncomplete[0],acc[0],acc[1],tot,time.process_time()-t0,guard()))
