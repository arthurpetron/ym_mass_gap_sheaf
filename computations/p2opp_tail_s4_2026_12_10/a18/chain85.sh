#!/bin/bash
# A85 (strictly serial): finish tiles 6_0, 7_0 as 2x2 checkpointed sub-tiles (resume /tmp/ym35/a85 copy of A84 ckpt), then verifier, certifier, Fourier grid.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
echo "== tube $(date +%T) $(grep MemAvailable /proc/meminfo)"
OUT82=/tmp/ym35/a85 WALLCAP=${WC85:-2100} NMAX=24 ./run18.sh a85_tube a85_global_tube.py; tail -1 logs/a85_tube.res; grep -E "TILES|TILE_DONE|RUN_DONE|WALLCAP|Error" logs/a85_tube.out
echo TUBE_DONE $(date +%T)
echo "== verify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a85_verify a85_tube_verify.py; tail -1 logs/a85_verify.res; grep -E "VERIFY|Error" logs/a85_verify.out | cut -c1-1500
echo "== certify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a85_cert a85_tube_certify.py; tail -1 logs/a85_cert.res; grep -E "STAGED|RESIDUALS|CERT|Error|error" logs/a85_cert.out | cut -c1-2500
./run18.sh a85_four a85_fourier.py; grep FOUR logs/a85_four.out
echo CHAIN85_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
