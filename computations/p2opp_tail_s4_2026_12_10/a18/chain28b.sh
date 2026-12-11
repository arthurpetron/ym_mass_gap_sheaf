#!/bin/bash
# A28 chain b (after chain a): single-psi dual / c-probe (probe28) at (0,0), (pi/2,0) [psi = pi/2, A27 ascent ends] and at the fourth corner (pi/2,3pi/2)
# [Lend_r1]; psi-dependence probe at (pi/2,3pi/2); psi-transport search (sym28) at (0,0), (pi/2,0), control (rho,rho).
cd "$(dirname "$0")"; unset A18DATA; D=$PWD; P2=1.5707963267948966
while [ ! -f logs/chain28a.done ]; do sleep 5; done
DATA25=$D/data27/kc00 BTAG=kc00 ./run18.sh probe28_c00 probe28.py Lc00_pi2.bin $P2 c00
DATA25=$D/data27/kch0 BTAG=kch0 ./run18.sh probe28_ch0 probe28.py Lch0_pi2.bin $P2 ch0
cp data25/kr1/Lend_r1.bin data28/kcq/Lend_r1.bin
DATA25=$D/data28/kcq BTAG=kcq ./run18.sh probe28_cq probe28.py Lend_r1.bin $P2 cq
./run18.sh probe27_cq probe27.py $D/data28/kcq kcq
./run18.sh sym28 sym28.py $D/data27/kc00:kc00,$D/data27/kch0:kch0,$D/data25/kr1:kr1
echo done > logs/chain28b.done
