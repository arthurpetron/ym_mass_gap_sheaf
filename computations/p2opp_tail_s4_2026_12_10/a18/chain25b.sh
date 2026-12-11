#!/bin/bash
# A25 chain b: reaches of the A22 centre multipliers at (rho, rho), K-real verifier (cb3 upward reach from 1.0 done separately: logs/v25cb3_up.out)
cd "$(dirname "$0")"; unset A18DATA; export DATA25=$PWD/data25/kr1 BTAG=kr1
TAG=cb3_r1_down ./run18.sh v25cb3d verify25.py c:cb3_81_1335 1.0 1.0 0.6
TAG=w75_r1 ./run18.sh v25w75 verify25.py c:w715_75 0.0 1.0
echo done > logs/chain25b.done
