#!/bin/bash
# A25 chain d: build the gap-closing combination (0.985 w715_75 + 0.015 cb3_81_1335) and certify the 3-window tiling of [0, pi/2] at (rho, rho):
#   W1 = Lgap_t0.985 on [0, 0.8135], W2 = cb3_81_1335 on [0.8125, 1.3175], W3 = Lend_r1 on [1.317, pi/2]; base (Lam x (1+1e-6)) then stress (x 1.05)
cd "$(dirname "$0")"; unset A18DATA; export DATA25=$PWD/data25/kr1 BTAG=kr1
TAG=gap985_r1 OUT=Lgap ./run18.sh c25g985 combo25.py c:w715_75 c:cb3_81_1335 0.985 0.0,0.8135 0.985
for LF in 1.0 1.05; do
  LAMF=$LF TAG=W1_r1_L$LF ./run18.sh v25W1_$LF verify25.py k:Lgap_t0.985.bin 0.0 0.8135
  LAMF=$LF TAG=W2_r1_L$LF ./run18.sh v25W2_$LF verify25.py c:cb3_81_1335 0.8125 1.3175
  LAMF=$LF TAG=W3_r1_L$LF ./run18.sh v25W3_$LF verify25.py k:Lend_r1.bin 1.317 1.5707963267948966
done
echo done > logs/chain25d.done
