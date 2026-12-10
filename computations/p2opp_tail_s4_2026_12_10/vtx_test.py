import sys; sys.path.insert(0, '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10')

import numpy as np, time
from vtx_common import *
for (na,nt,nph) in [(24,24,48),(32,32,64),(44,44,88)]:
    U,Wt = quad(na,nt,nph)
    print(na, 'sum W', Wt.sum(), 'n', len(Wt))
    c0 = np.array([1.,0,0,0]); cm = -c0
    rng = np.random.default_rng(0); C = rng.normal(size=(3,4)); C/= np.linalg.norm(C,axis=1)[:,None]
    for S in (2,3,4):
        x0 = U@c0
        for cs,name in [([cm,cm,cm],'antip'), (list(C),'rand')]:
            phi = np.prod([kser(U@c,0,SM) for c in cs],0)
            I = np.sum(Wt*kser(x0,0,SM)*phi); J = np.sum(Wt*kser(x0,S+1,SM)*phi)
            print(' S',S,name,'I',I,'J/I',J/I)
