#!/bin/bash
# A28 chain a: fourth corner t = (pi/2, 3pi/2) [TA = 0, TB = pi]: T_ex blocks + K-real build (c = 0.715).
cd "$(dirname "$0")"; unset A18DATA; D=$PWD; PI=3.141592653589793
mkdir -p data28/tcq
A18DATA=$D/data28/tcq TA=0.0 TB=$PI ./run18.sh texb28_cq texb22.py 4
TA=0.0 TB=$PI TEXB=$D/data28/tcq OUT25=$D/data28/kcq TAG=kcq ./run18.sh build28_cq build25.py 0.715
echo done > logs/chain28a.done
