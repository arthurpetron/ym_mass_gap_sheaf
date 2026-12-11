#!/bin/bash
# A25 chain: sym25 then build25 at (rho, rho) (sequential; one heavy job at a time)
cd "$(dirname "$0")"; unset A18DATA
./run18.sh sym25 sym25.py 0.715 0.0,0.8,1.5707963267948966
TA=0.028166 TB=0.028166 TEXB=$PWD/data24/r1 OUT25=$PWD/data25/kr1 TAG=kr1 ./run18.sh build25 build25.py 0.715
echo done > logs/chain25a.done
