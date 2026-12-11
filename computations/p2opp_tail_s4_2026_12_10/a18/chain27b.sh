#!/bin/bash
# A27 chain b (after chain a): swap27 (S12 checks); check26 probe of the corners t=(0,0), (pi/2,0) at psi in {0,0.8,1.317,pi/2};
# K-real psi = pi/2 ascents (25 iters) at both corners from Lend_r1; then t = (pi,0) corner build [TA=pi/2, TB=-pi/2] + probe.
cd "$(dirname "$0")"; unset A18DATA; D=$PWD; H=$(python3 -c "import math;print(-math.pi/2)"); P2=1.5707963267948966
while [ ! -f logs/chain27a.done ]; do sleep 5; done
mkdir -p data27; ./run18.sh swap27 swap27.py
export DATA25=$D/data25/kr1 BTAG=kr1
TAG=c27_r1 ./run18.sh check27 check26.py $D/data25/kr1 $D/data27/kc00:kc00:0,$D/data27/kch0:kch0:0 0,0.8,1.317,$P2
for c in c00 ch0; do cp data25/kr1/Lend_r1.bin data27/k$c/Lend_r1.bin
  DATA25=$D/data27/k$c BTAG=k$c TAG=$c"_pi2" ./run18.sh solve27_$c solve25.py k:Lend_r1.bin $P2 25 L$c"_pi2"
done
echo done > logs/chain27b.done
mkdir -p data27/tcp0; A18DATA=$D/data27/tcp0 TA=$P2 TB=$H ./run18.sh texb27_cp0 texb22.py 4
TA=$P2 TB=$H TEXB=$D/data27/tcp0 OUT25=$D/data27/kcp0 TAG=kcp0 ./run18.sh build27_cp0 build25.py 0.715
TAG=c27_r2 ./run18.sh check27b check26.py $D/data25/kr1 $D/data27/kcp0:kcp0:0 0,0.8,1.317,$P2
echo done > logs/chain27c.done
