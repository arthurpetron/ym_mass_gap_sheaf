#!/bin/bash
# A26 chain a: K-real build (build25.py, c = 0.715) at (2rho,2rho) [data24/r2], (rho,3rho) [data25/od], (-4rho,-4rho) [data24/m4; mirror of (4rho,4rho) by Theorem M]
cd "$(dirname "$0")"; unset A18DATA; R=0.028166
TA=$(python3 -c "print(2*$R)") TB=$(python3 -c "print(2*$R)") TEXB=$PWD/data24/r2 OUT25=$PWD/data26/kr2 TAG=kr2 ./run18.sh build26_kr2 build25.py 0.715
TA=$R TB=$(python3 -c "print(3*$R)") TEXB=$PWD/data25/od OUT25=$PWD/data26/kod TAG=kod ./run18.sh build26_kod build25.py 0.715
TA=$(python3 -c "print(-4*$R)") TB=$(python3 -c "print(-4*$R)") TEXB=$PWD/data24/m4 OUT25=$PWD/data26/km4 TAG=km4 ./run18.sh build26_km4 build25.py 0.715
echo done > logs/chain26a.done
