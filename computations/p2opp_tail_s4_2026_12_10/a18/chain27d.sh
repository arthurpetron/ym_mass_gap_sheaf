#!/bin/bash
# A27 chain d (after chain c): continue the (2rho,2rho) end-window ascent from Lend_r2 (15 more iterations, psi in {1.317, 1.45, pi/2}).
cd "$(dirname "$0")"; unset A18DATA; D=$PWD
while [ ! -f logs/chain27c.done ]; do sleep 5; done
DATA25=$D/data26/kr2 BTAG=kr2 TAG=end_r3 ./run18.sh solve27_r2end solve25.py k:Lend_r2.bin 1.317,1.45,1.5707963267948966 15 Lend_r3
echo done > logs/chain27d.done
