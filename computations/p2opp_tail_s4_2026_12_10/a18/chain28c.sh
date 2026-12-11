#!/bin/bash
# A28 chain c (after chain b's sym28): probe28 runs (chain b's probe28 calls failed on the kern ex_block centre-twist assertion; probe28 now patches ex_block from TEXB).
cd "$(dirname "$0")"; unset A18DATA; D=$PWD; P2=1.5707963267948966; H=$(python3 -c 'import math;print(-math.pi/2)')
while [ ! -f logs/chain28b.done ]; do sleep 3; done
TA=$H TB=$H TEXB=$D/data27/tc00 DATA25=$D/data27/kc00 BTAG=kc00 ./run18.sh probe28_c00 probe28.py Lc00_pi2.bin $P2 c00
TA=0.0 TB=$H TEXB=$D/data27/tch0 DATA25=$D/data27/kch0 BTAG=kch0 ./run18.sh probe28_ch0 probe28.py Lch0_pi2.bin $P2 ch0
TA=0.0 TB=3.141592653589793 TEXB=$D/data28/tcq DATA25=$D/data28/kcq BTAG=kcq ./run18.sh probe28_cq probe28.py Lend_r1.bin $P2 cq
echo done > logs/chain28c.done
