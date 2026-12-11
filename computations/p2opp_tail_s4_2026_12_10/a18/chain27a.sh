#!/bin/bash
# A27 chain a: (i) strict verify25 of lifted W2 (LW2up_r1) at (rho,rho) on [0.8125, 1.3175], base Lam;
# (ii) T_ex blocks + K-real build (c = 0.715) at the high-symmetry corners t = (0,0) [TA=TB=-pi/2] and t = (pi/2,0) [TA=0, TB=-pi/2]
cd "$(dirname "$0")"; unset A18DATA; D=$PWD; H=$(python3 -c "import math;print(-math.pi/2)")
DATA25=$D/data25/kr1 BTAG=kr1 LAMF=1.0 TAG=W2up_r1_L1.0 ./run18.sh v27W2_1.0 verify25.py k:LW2up_r1.bin 0.8125 1.3175
for spec in "c00 $H $H" "ch0 0.0 $H"; do set -- $spec; mkdir -p data27/t$1
  A18DATA=$D/data27/t$1 TA=$2 TB=$3 ./run18.sh texb27_$1 texb22.py 4
  TA=$2 TB=$3 TEXB=$D/data27/t$1 OUT25=$D/data27/k$1 TAG=k$1 ./run18.sh build27_$1 build25.py 0.715
done
echo done > logs/chain27a.done
