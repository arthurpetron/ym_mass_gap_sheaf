"""Independent check of the 3D code path: Z2 on the 1x1x1 cube in the face-flux basis
(6 faces, even total flux; each of the 12 links flips its two faces)."""
import itertools, math, numpy as np
from z2_ladder import gaps, box
sites, links, plaqs = box((1,1,1))
states=[s for s in itertools.product([0,1],repeat=6) if sum(s)%2==0]
ix={s:i for i,s in enumerate(states)}
lf=[[p for p,P in enumerate(plaqs) if l in P] for l in range(len(links))]
assert all(len(x)==2 for x in lf)
for beta in (0.35,0.7,1.0):
    t=math.exp(-2*beta); n=len(states)
    D=np.diag([math.exp(0.5*beta*sum(1-2*b for b in s)) for s in states])
    K=np.eye(n)
    for a,b in lf:
        X=np.zeros((n,n))
        for s in states:
            u=list(s); u[a]^=1; u[b]^=1; X[ix[s],ix[tuple(u)]]=1
        K=K@(np.eye(n)+t*X)
    ev=np.sort(np.linalg.eigvalsh(D@K@D))[::-1]
    print(beta, ev[1]/ev[0], gaps((1,1,1),beta)[1])
