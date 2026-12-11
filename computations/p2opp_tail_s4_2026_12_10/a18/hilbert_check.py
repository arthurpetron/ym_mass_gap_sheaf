"""A18 item 2 (NUMERIC sanity for Lemma X): for a positive matrix B and a perturbation B2 = B .* (1 + E), with phi = log(1 + E):
 (i) Delta is invariant under separable scaling B -> diag(a) B diag(b): Delta(D_a B D_b) = Delta(B).
 (ii) Delta(B2) - Delta(B) <= Omega(phi), Omega = sup_{x,x',y,y'} |phi(x,y)-phi(x,y')-phi(x',y)+phi(x',y')| (mixed oscillation).
 (iii) Omega only sees the coupled part: if E = a(x)+b(y) exactly then Omega = 0 (so Delta unchanged to all orders when the perturbation
       on log scale is additively separable, and to first order when E is separable).
 (iv) trivial bound Omega <= 2*(log(1+Emax) - log(1-Emax)) when |E| <= Emax; the sharp driver is the y-oscillation of phi.
Delta(B) = max log cross ratio = projective (Hilbert) diameter of the positive kernel."""
import numpy as np
rng = np.random.default_rng(0)
def Delta(B):
    L = np.log(B); # cross ratio log = L[x,y]+L[x2,y2]-L[x,y2]-L[x2,y]
    nx, ny = B.shape; best = 0.0
    # vectorised over pairs is O(n^4); keep n small
    for x in range(nx):
        for x2 in range(x+1, nx):
            d = L[x][None,:]-L[x2][None,:]            # (1,ny)
            dd = d[0][:,None]-d[0][None,:]
            best = max(best, np.abs(dd).max())
    return best
def mixed_osc(phi):
    nx, ny = phi.shape; best=0.0
    for x in range(nx):
        for x2 in range(x+1,nx):
            d=phi[x]-phi[x2]; dd=d[:,None]-d[None,:]; best=max(best,np.abs(dd).max())
    return best
n=7
B=np.exp(rng.normal(size=(n,n)))
a=rng.normal(size=n); b=rng.normal(size=n)
B_sep=(np.exp(a)[:,None])*B*(np.exp(b)[None,:])
print('sep invariance: Delta(B)=%.6f Delta(DaBDb)=%.6f diff=%.2e'%(Delta(B),Delta(B_sep),abs(Delta(B)-Delta(B_sep))))
# coupled perturbation
for Emax in (0.05,0.1,0.19073):
    E=Emax*np.tanh(rng.normal(size=(n,n)))   # |E|<Emax
    B2=B*(1+E); phi=np.log(1+E)
    sh=Delta(B2)-Delta(B); Om=mixed_osc(phi); triv=2*(np.log(1+Emax)-np.log(1-Emax))
    # one-sided bound: 2 * oscillation in y of phi
    oy=max((phi[x].max()-phi[x].min()) for x in range(n)); two_oy=2*oy
    print('Emax=%.5f shift=%.5f <= Omega=%.5f <= 2*osc_y=%.5f <= trivial=%.5f'%(Emax,sh,Om,two_oy,triv))
# separable-plus-coupled: E = a(x)+b(y)+small coupled -> Omega sees only coupled
ax=0.15*rng.normal(size=n); by=0.15*rng.normal(size=n); cpl=0.02*rng.normal(size=(n,n))
E=ax[:,None]+by[None,:]+cpl; E=np.clip(E,-0.19,0.19); B2=B*(1+E); phi=np.log(1+E)
print('sep+coupled: shift=%.5f Omega=%.5f (coupled sup=%.4f) vs trivial on |E|<=%.3f = %.5f'%(Delta(B2)-Delta(B),mixed_osc(phi),np.abs(cpl).max(),np.abs(E).max(),2*(np.log(1+np.abs(E).max())-np.log(1-np.abs(E).max()))))
