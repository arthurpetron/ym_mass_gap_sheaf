#!/bin/bash
# A34 chain a: T_ex blocks + K-real build (c = 0.715) at twist t = (pi/4, 0) [TA = -pi/4, TB = -pi/2]
cd "$(dirname "$0")"; unset A18DATA; D=$PWD; H=$(python3 -c "import math;print(-math.pi/2)"); Q=$(python3 -c "import math;print(-math.pi/4)")
mkdir -p data34/tq40
A18DATA=$D/data34/tq40 TA=$Q TB=$H ./run18.sh texb34_q40 texb22.py 4
TA=$Q TB=$H TEXB=$D/data34/tq40 OUT25=$D/data34/kq40 TAG=kq40 ./run18.sh build34_q40 build25.py 0.715
echo done > logs/chain34a.done
