#!/bin/bash
# A26 chain c (after chain b), NUMERIC searches (certificate only via verify25.py):
# (i) K-real single-psi ascent at (-4rho,-4rho), psi = pi/2, from the mirror of Lend_r1 (transfers to (4rho,4rho) by Theorem M);
# (ii) end-window ascent at (2rho,2rho) on {1.317, 1.45, pi/2} from Lend_r1;  (iii) W2 headroom ascent at (rho, rho) on [0.8125, 1.3175] from cb3_81_1335.
cd "$(dirname "$0")"; unset A18DATA
while [ ! -f logs/chain26b.done ]; do sleep 5; done
BTAG=km4 DATA25=$PWD/data26/km4 /workspace/ym_tmgap_2026-11-15/venv2/bin/python3 -P mirror26.py $PWD/data25/kr1/Lend_r1.bin $PWD/data26/km4/Lend_r1_mir.bin
DATA25=$PWD/data26/km4 BTAG=km4 TAG=m4_pi2 ./run18.sh solve26_m4 solve25.py k:Lend_r1_mir.bin 1.5707963267948966 20 Lm4_pi2
cp data25/kr1/Lend_r1.bin data26/kr2/Lend_r1.bin
DATA25=$PWD/data26/kr2 BTAG=kr2 TAG=end_r2 ./run18.sh solve26_r2end solve25.py k:Lend_r1.bin 1.317,1.45,1.5707963267948966 10 Lend_r2
DATA25=$PWD/data25/kr1 BTAG=kr1 TAG=W2up_r1 ./run18.sh solve26_W2 solve25.py c:cb3_81_1335 0.8125,0.93,1.05,1.17,1.26,1.3175 8 LW2up_r1
echo done > logs/chain26c.done
