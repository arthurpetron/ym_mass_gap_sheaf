#!/bin/bash
# A34 chain c (replaces chain34b's last step): struct34 showed lmin(G'_cq(psi=0) + L32_cq) = -4.37e-5 < lmin(G'_cq(0)) = -3.14e-5,
# so (pi/2,3pi/2) at psi = 0 is run from a COLD start (L = 0), as A33 (pi,0); waits for the c = 0.90 run to finish.
cd "$(dirname "$0")"; D=$PWD
while ! grep -q '^exit=' logs/admm34_c00_M0.185.res 2>/dev/null; do sleep 5; done
RHO0=0.015 RHOMAX=0.020 DATA25=$D/data28/kcq BTAG=kcq EVERY=5 ./run18.sh admm34_cq_psi0 admm34.py zero 0 0 500 cq
echo done > logs/chain34c.done
