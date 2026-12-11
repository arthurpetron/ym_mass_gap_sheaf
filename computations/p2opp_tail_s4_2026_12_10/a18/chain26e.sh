#!/bin/bash
# A26 chain e (after chain d): conditional twist-ball certificate for W3 = Lend_r1 at (rho, rho) on [1.317, pi/2] with EXTRA = 5e-7.
cd "$(dirname "$0")"; unset A18DATA; D=$PWD
while [ ! -f logs/chain26d.done ]; do sleep 5; done
DATA25=$D/data25/kr1 BTAG=kr1 EXTRA=5e-7 TAG=W3ball_r1 ./run18.sh v26W3ball verify26.py k:Lend_r1.bin 1.317 1.5707963267948966
echo done > logs/chain26e.done
