"""A11: largest certifiable product-ball radius r*(x) of the bb3 ratio enclosure at random Haar centres; box-count extrapolation.
NUMERIC (extrapolation); each individual positive bound is rigorous* (float)."""
import sys,os,json,time; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
CL=sys.argv[1]; NP=int(sys.argv[2]); sys.argv=['x','ex9149',CL,'0']
exec(open(os.path.join(D,"bb3l.py")).read().split('t0 = time.time()')[0])
from common11 import haar, res
q=haar(np.random.default_rng(11),NP); rstar=[]; t=time.time(); nb=0
for x in q:
  lo,hi=0.0,1.2
  LB,_,_=bound([(x[i],1e-3,1.0) for i in range(3)]); nb+=1
  if LB<=0: rstar.append(0.0); continue
  for it in range(9):
    r=0.5*(lo+hi); LB,_,_=bound([(x[i],r,1.0) for i in range(3)]); nb+=1
    if LB>0: lo=r
    else: hi=r
  rstar.append(lo)
rs=np.array(rstar); sec=(time.time()-t)/nb
vb=4/3*np.pi*np.maximum(rs,1e-3)**3; V=2*np.pi**2
N_ball=float(np.mean((V/vb)**3)); N_cube=N_ball*(4/3*np.pi/(2/np.sqrt(3))**3)**3
out=dict(c=C,npts=NP,rstar=dict(min=float(rs.min()),q10=float(np.quantile(rs,.1)),q50=float(np.median(rs)),max=float(rs.max())),
 N_balls_est=N_ball,N_cubes_est=N_cube,sec_per_box=sec,cpu_s_est_cubes=N_cube*sec,res=res('probe'))
print(json.dumps(out,indent=1)); json.dump(out,open('probe_llip%s_c%s.json'%(os.environ.get('LLIP','none'),CL),'w'),indent=1)
