#!/bin/bash
# A25 chain c: wait for the end-window solve, then the gap-closure convex scan (w715_75 <-> cb3_81_1335) at (rho, rho)
cd "$(dirname "$0")"; unset A18DATA; export DATA25=$PWD/data25/kr1 BTAG=kr1
while pgrep -f "solve25.py" > /dev/null; do sleep 5; done
TAG=gap_r1 OUT=Lgap ./run18.sh c25gap combo25.py c:w715_75 c:cb3_81_1335 1.0,0.97,0.94,0.9,0.85,0.8,0.2,0.15,0.1,0.05,0.0 0.0,0.05,0.2,0.4,0.6,0.7,0.76,0.79,0.8,0.805,0.8094,0.8117,0.815,0.82,0.85,0.9,1.0,1.1,1.2,1.25,1.29,1.31,1.3208
echo done > logs/chain25c.done
