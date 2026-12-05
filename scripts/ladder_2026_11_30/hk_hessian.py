"""Hessian of V = -log f on S^3=SU(2) (unit-sphere metric, Ric = 2) for the
heat-kernel plaquette weight f(theta)=sum_s (s+1) w^{s(s+2)} sin((s+1)th)/sin th,
w = 779/1000 (heat time t = -ln w).  Class function g(theta): eigenvalues of Hess g
are g'' (radial) and g' cot(theta) (2 tangential).  Reports the most negative
eigenvalue of Hess V = -Hess log f, i.e. the worst curvature loss per unit |dU_p|^2."""
import numpy as np
w=0.779; S=40
th=np.linspace(1e-4,np.pi-1e-4,200001)
def f(t):
    return sum((s+1)*w**(s*(s+2))*np.sin((s+1)*t)/np.sin(t) for s in range(S))
g=np.log(f(th)); h=th[1]-th[0]
g1=np.gradient(g,h); g2=np.gradient(g1,h)
rad=-g2; tan=-g1/np.tan(th)
lo=np.minimum(rad,tan)
i=np.argmin(lo)
print("t=-ln w =",-np.log(w))
print("min eigen Hess V = %.4f at theta=%.4f (rad %.4f tan %.4f)"%(lo[i],th[i],rad[i],tan[i]))
print("max eigen Hess V = %.4f"%np.max(np.maximum(rad,tan)))
print("Hess V at theta~0: rad %.4f  (Gaussian 1/(2t)=%.4f)"%(rad[10],1/(2*-np.log(w))))
print("f(pi)/f(0) =",f(np.array([np.pi-1e-6]))[0]/f(np.array([1e-6]))[0])
# robust profile away from the endpoint (g'(pi)=0 so tan -> rad there)
for T in [0.5,1.0,1.5,2.0,2.5,2.8,3.0,3.1,3.13]:
    j=np.searchsorted(th,T); print("theta=%.2f  HessV rad=%.4f tan=%.4f"%(th[j],rad[j],tan[j]))
m=th<3.13
print("min over theta<3.13: %.4f"%np.min(np.minimum(rad,tan)[m]))
# single-plaquette marginal  f(theta) sin^2(theta) dtheta  (Haar on S^3 radial density)
dens=f(th)*np.sin(th)**2; dens/=np.trapezoid(dens,th)
neg=np.minimum(0,np.minimum(rad,tan)); neg[~m]=np.min(np.minimum(rad,tan)[m])
z=np.where(np.minimum(rad,tan)<0)[0][0]
print("Hess V turns negative at theta=%.4f; P(theta>that)=%.4f"%(th[z],np.trapezoid(dens[z:],th[z:])))
print("E[neg part of min eig] per plaquette = %.4f"%np.trapezoid(dens*neg,th))
for T in [2.0,2.5,2.8]:
    j=np.searchsorted(th,T); print("P(theta>%.1f)=%.3e"%(T,np.trapezoid(dens[j:],th[j:])))
