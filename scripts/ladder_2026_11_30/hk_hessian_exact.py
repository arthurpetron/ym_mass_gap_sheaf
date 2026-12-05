"""Exact-rational series value of Hess(-log f) at theta=pi and theta=0 (unit S^3 metric),
w = 779/1000.  Near pi: f(pi-phi) = sum (-1)^s (s+1)^2 w^{c4} (1 - c4 phi^2/6 + ...),
so Hess(-log f)(pi) = B/(3A), A = sum (-1)^s (s+1)^2 w^{c4}, B = sum (-1)^s (s+1)^2 c4 w^{c4}.
Similarly at 0 with all signs +.  Series truncated at s<=S with a rigorous geometric tail bound."""
from fractions import Fraction as F
w=F(779,1000); S=14
c4=lambda s:s*(s+2)
def sums(sign):
    A=sum((sign**s)*(s+1)**2*w**c4(s) for s in range(S+1))
    B=sum((sign**s)*(s+1)**2*c4(s)*w**c4(s) for s in range(S+1))
    return A,B
# tail: sum_{s>S} (s+1)^2 c4 w^{c4} <= first term * 2 (ratio < 1/2 for s>=S)
tail=2*(S+2)**2*c4(S+1)*w**c4(S+1)
for name,sg in (("pi",-1),("0",1)):
    A,B=sums(sg)
    v=B/(3*A)
    print(name,"A=%.12f B=%.12f Hess(-log f)=%.10f  (tail<=%.1e)"%(float(A),float(B),float(v),float(tail)))
A,B=sums(-1); hp=B/(3*A)
print("4D link-metric Bakry-Emery value at U_e=-1 (all 6 plaquettes at pi): Ric 2 + 6*%.4f = %.4f"%(float(hp),2+6*float(hp)))
print("circulating horizontal direction on p0 (U_e=-1 config): per unit |v|^2: (2*4 + 16*h_pi + 5*h_pi + 15*h_0)/4 =",
      float((8+21*hp+15*sums(1)[1]/(3*sums(1)[0]))/4))
