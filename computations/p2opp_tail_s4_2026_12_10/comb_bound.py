
"""Combinatorial bound E(gamma, gamma2, eps) for the vertex-cancellation tail lemma (exact arithmetic on the bound; proved rule).
Lattice: links a=0..L-1 (ring, bipartite for even L), slices i=1..n-1, steps i=1..n (step i joins slice i-1 and i; slice 0 = x, slice n = y fixed).
Rule V_odd: vertex (a,i) with a+i odd owns its two temporal steps i, i+1.  Even links own all steps; odd links leave steps 1 and n orphaned.
Orphan (a,1) gets gamma iff (a,2),(a-1,1),(a+1,1) are unused, else eps (pointwise).  Same at the far end."""
import itertools, json, sys
from fractions import Fraction as Fr
def E_bound(g, g2, eps, L=4, n=8):
    u = 2*g + g2
    # start region: even owners (a,1) a even; odd owners (a,2) a odd; orphans step 1 on odd links
    ev = [a for a in range(L) if a%2==0]; od = [a for a in range(L) if a%2==1]
    F = 0
    for E_used in itertools.product([0,1], repeat=len(ev)):
        for O_used in itertools.product([0,1], repeat=len(od)):
            for R in itertools.product([0,1], repeat=len(od)):
                wgt = 1
                for e in E_used: wgt *= (u if e else 1)
                for o in O_used: wgt *= (u if o else 1)
                Eu = dict(zip(ev,E_used)); Ou = dict(zip(od,O_used))
                for a,r in zip(od,R):
                    if r:
                        free = (not Ou[a]) and (not Eu[(a-1)%L]) and (not Eu[(a+1)%L])
                        wgt *= (g if free else eps)
                F += wgt
    n_own_total = L//2 * (n//2) + L//2 * (n//2 - 1)   # even links own n/2 vertices, odd links n/2-1
    n_mid = n_own_total - 2*(L//2) - 2*(L//2)          # minus start/end owners
    return F*F*(1+u)**n_mid - 1, F, n_mid
if __name__ == '__main__':
    eps4 = 0.821
    out = {}
    for S,g,g2,eps in [(4,3.3252e-3,1.171e-5,0.821),(4,3.4e-3,1.2e-5,0.821),(4,4e-3,2e-5,0.821),(4,6e-3,5e-5,0.821),(4,8.5e-3,1e-4,0.821),(3,0.0990,1e-3,8.53),(3,0.0990,0.0990**2,8.53)]:
        E,F,nm = E_bound(g,g2,eps)
        import math
        dD = 2*math.log((1+E)/(1-E)) if E<1 else float('inf')
        print(f'S={S} gamma={g} gamma2={g2} eps={eps}: E={E:.5f}  (first-order 32*gamma={32*g:.4f}, F_start={F:.6f}, n_mid={nm})  Delta shift={dD:.4f}  Delta<= {3.5893583586627793+dD:.4f}')
        out[f'S{S}_g{g}'] = dict(E=E, dDelta=dD)
    json.dump(out, open(sys.argv[1],'w'), indent=1) if len(sys.argv)>1 else None
