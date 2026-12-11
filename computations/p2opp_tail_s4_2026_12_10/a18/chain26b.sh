#!/bin/bash
# A26 chain b (after chain a): T_ex blocks + K-real build at (3rho, rho) (a1-direction secant), then the coarse-grid transport probe check26.py
cd "$(dirname "$0")"; R=0.028166
while [ ! -f logs/chain26a.done ]; do sleep 5; done
mkdir -p data26/td; A18DATA=$PWD/data26/td TA=$(python3 -c "print(3*$R)") TB=$R ./run18.sh texb26_td texb22.py 4
unset A18DATA; TA=$(python3 -c "print(3*$R)") TB=$R TEXB=$PWD/data26/td OUT25=$PWD/data26/kdo TAG=kdo ./run18.sh build26_kdo build25.py 0.715
export DATA25=$PWD/data25/kr1 BTAG=kr1
TAG=r1 ./run18.sh check26 check26.py $PWD/data25/kr1 $PWD/data25/kr1:kr1:0,$PWD/data26/kr2:kr2:0,$PWD/data26/kod:kod:0,$PWD/data26/kdo:kdo:0,$PWD/data26/km4:km4:1 0,0.4,0.8,0.813,1.05,1.317,1.45,1.5707963267948966
echo done > logs/chain26b.done
