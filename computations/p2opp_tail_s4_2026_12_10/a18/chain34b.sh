#!/bin/bash
# A34 chain b (after chain34a): structural t1 = 0 edge check; c = 0.90 headroom at (0,0) (FULL B, exact G'(0.90)); (pi/2,3pi/2) at psi = 0.
cd "$(dirname "$0")"; D=$PWD; P2=1.5707963267948966
while [ ! -f logs/chain34a.done ]; do sleep 5; done
./run18.sh struct34 struct34.py
BFULL=1 STOP_P=1.0 RHO0=0.02 RHOMAX=0.025 DATA25=$D/data27/kc00 BTAG=kc00 EVERY=5 ./run18.sh admm34_c00_M0.185 admm34.py L31_c00_M0.bin $P2 0.185 420 c00
# (not run: chain34b was stopped after the c = 0.90 job; struct34 showed L32_cq is a worse warm start at psi = 0 than L = 0, see chain34c.sh)
# RHO0=0.015 RHOMAX=0.020 DATA25=$D/data28/kcq BTAG=kcq EVERY=5 ./run18.sh admm34_cq_psi0 admm34.py L32_cq_M0.bin 0 0 540 cq
echo done > logs/chain34b.done
