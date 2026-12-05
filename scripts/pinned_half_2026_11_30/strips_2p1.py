"""2+1D: (A) pinned strip halves, glued extent n=1, transverse L = 1,2,3 (rotor chain, Sigma = path => zeta ~ 1);
(B) glued 2x1 box (two half-squares sharing the Sigma link, Sigma dynamic) = gauge-invariant reference;
(B') pinned half of glued extent n=2 (1x2 cells along the glued direction, transverse 1).
Singlet = residual diagonal SU(2) singlet (what gauge-invariant observables see under static pinning)."""
import numpy as np, sys, time, resource, os
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from network import *

def log_res(tag):
    la = os.getloadavg()[0]
    mem = [l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]
    print(f'  [{tag}] cpu {time.process_time():.1f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB '
          f'load1 {la:.2f} MemAvailable {int(mem)/1024/1024:.2f}GiB', flush=True)

def gaps(net, k=8, pen=0.0):
    ev, Jl, _ = top_eigs(net, k=k)
    Js = (-1 + np.sqrt(1 + 4 * np.clip(Jl, 0, None))) / 2
    out = [(ev[i] / ev[0], Js[i]) for i in range(k)]
    full = -np.log(ev[1] / ev[0])
    sing = [i for i in range(1, k) if Js[i] < 1e-3]
    if sing:
        msing = -np.log(ev[sing[0]] / ev[0])
    else:
        e2, J2, _ = top_eigs(net, k=3, penalty=50.0)
        msing = -np.log(e2[1] / e2[0])
    return full, msing, out

def chain(S, L):
    net = Net(S, L)
    for k in range(L):
        net.add_link_kin(k); net.add_pot(fmat(S), k)
    net.add_vertex([(0, 'row')]); net.add_vertex([(L - 1, 'col')])
    for k in range(1, L):
        net.add_vertex([(k - 1, 'col'), (k, 'row')])
    return net

def glued21(S):
    net = Net(S, 2)
    for k in range(2):
        net.add_link_kin(k); net.add_pot(fmat(S), k)
        net.add_vertex([(k, 'row')]); net.add_vertex([(k, 'col')])
    net.add_vertex([(0, 'col'), (1, 'col')])   # Sigma link kinetic = joint rotation at y
    return net

def pinned_n2(S):
    """half = 2 cells along the glued direction: sites (0..2)x(0..1), Sigma = link at x=2.
    Gauge-fixed (interior gauge only): W1 = near cell's far rung transported to Sigma (x=1 rung), W2 = far rung (x=0)
    transported to Sigma.  Near plaquette f(W1), far plaquette f(W1^{-1} W2) -> use variables P1 = W1, P2 = W1^{-1}W2?
    Simpler: interior vertices at x=1 gauge-fixed by the near horizontal links, x=0 by the far horizontal links;
    then near cell: f(zeta W1^{-1}); far cell: f(W1 W2^{-1}) (rungs W1 (x=1), W2 (x=0), both from y-row to x-row).
    Kinetic: rung kernels w^{cas}(W1), w^{cas}(W2); horizontal links: near ones at Sigma vertices rotate W1 AND (through the
    re-gauge of x=1 vertices, which also carry the far horizontals) W2 -> joint vertex rotation of (W1,W2) at x and at y;
    far horizontals rotate W2 alone at both ends."""
    return None

if __name__ == '__main__':
    print('(A) pinned n=1 strips, 2+1D'); 
    for (S, L) in ((10, 1), (5, 2), (7, 2), (9, 2), (3, 3), (4, 3), (5, 3)):
        t = time.time(); net = chain(S, L)
        full, sing, out = gaps(net, k=8 if L < 3 else 6)
        print(f' L={L} S={S}: full gap m = {full:.5f}  singlet gap m = {sing:.5f}  ({time.time()-t:.0f}s)')
        print('   top:', ', '.join(f'{r:.5f}(J={J:.0f})' for r, J in out[:6]), flush=True)
        log_res(f'L{L}S{S}')
    print('(B) glued 2x1 box, gauge-invariant gap (singlet)')
    for S in (5, 7, 9):
        net = glued21(S); full, sing, out = gaps(net, k=6)
        print(f' S={S}: singlet (gauge-invariant) gap m = {sing:.5f}; [non-singlet top {full:.5f} unphysical]')
        print('   top:', ', '.join(f'{r:.5f}(J={J:.0f})' for r, J in out[:6]), flush=True)
        log_res(f'glued S{S}')
