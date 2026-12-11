#!/bin/bash
# A26 chain d (after chain c): anti-diagonal / swap twist differences; then strict verify25 probes of the new solves.
cd "$(dirname "$0")"; unset A18DATA; D=$PWD
while [ ! -f logs/chain26c.done ]; do sleep 5; done
BTAG=kr1 DATA25=$D/data25/kr1 TAG=r1 ./run18.sh diff26 diff26.py $D/data26/kod:$D/data26/kr2,$D/data26/kdo:$D/data26/kod 0,0.8135,1.317,1.5707963267948966
DATA25=$D/data26/km4 BTAG=km4 TAG=m4_pi2 ./run18.sh v26m4 verify25.py k:Lm4_pi2.bin 1.5707963267948966 1.5707963267948966 1.2
DATA25=$D/data26/kr2 BTAG=kr2 TAG=W3_r2 ./run18.sh v26r2end verify25.py k:Lend_r2.bin 1.317 1.5707963267948966 1.2
echo done > logs/chain26d.done
