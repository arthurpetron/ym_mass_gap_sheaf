# Float sanity check (NOT part of the certificate): two-pin E[D(x)] by quadrature vs the closed form.
import math, random
w=0.5
def f(cosphi):  # heat kernel at half-angle phi: sum (s+1) w^{s(s+2)} U_s(cos phi)
    th=math.acos(max(-1,min(1,cosphi))); r=0
    for s in range(12):
        Us=(s+1) if abs(math.sin(th))<1e-12 else math.sin((s+1)*th)/math.sin(th)
        r+=(s+1)*w**(s*(s+2))*Us
    return r
def qmul(a,b):
    a0,a1,a2,a3=a;b0,b1,b2,b3=b
    return (a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0)
random.seed(1)
for phi in (0.0,0.7,1.6,2.5,3.0):
    C=(math.cos(phi),0,0,math.sin(phi))
    acc=[0.0]*4; Z=0.0; n=400000
    for _ in range(n):
        g=[random.gauss(0,1) for _ in range(4)]; nr=math.sqrt(sum(x*x for x in g)); x=tuple(v/nr for v in g)
        p=f(x[0])*f(qmul(x,C)[0]); Z+=p
        for i in range(4): acc[i]+=p*x[i]
    m=[a/Z for a in acc]   # E[x] as quaternion; D^{1/2}(x) op norm of E = |E quaternion| (quaternion mean, norm on R^4)
    # E[D(x)] = m0*1 + i(m.sigma) form; eigenvalues m0 +- i|m_vec| -> op norm sqrt(m0^2+|mv|^2)
    rho=math.sqrt(sum(v*v for v in m))
    print(f"phi={phi:.2f} MC rho2={rho:.4f}")
