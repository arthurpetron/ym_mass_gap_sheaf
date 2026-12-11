#!/bin/bash
# A28 chain e (after chain c): probe28b (correct rank-1 c-family) at (0,0), (pi/2,0), (pi/2,3pi/2); then sym28.
cd "$(dirname "$0")"; unset A18DATA; D=$PWD; P2=1.5707963267948966; H=$(python3 -c 'import math;print(-math.pi/2)')
while [ ! -f logs/chain28c.done ]; do sleep 3; done
TA=$H TB=$H TEXB=$D/data27/tc00 DATA25=$D/data27/kc00 BTAG=kc00 ./run18.sh probe28b_c00 probe28b.py Lc00_pi2.bin $P2 c00
TA=0.0 TB=$H TEXB=$D/data27/tch0 DATA25=$D/data27/kch0 BTAG=kch0 ./run18.sh probe28b_ch0 probe28b.py Lch0_pi2.bin $P2 ch0
TA=0.0 TB=3.141592653589793 TEXB=$D/data28/tcq DATA25=$D/data28/kcq BTAG=kcq ./run18.sh probe28b_cq probe28b.py Lend_r1.bin $P2 cq
./run18.sh sym28 sym28.py $D/data27/kc00:kc00,$D/data27/kch0:kch0,$D/data25/kr1:kr1
echo done > logs/chain28e.done
