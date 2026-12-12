#!/bin/bash
# A84 (strictly serial): finish global eta=0.20 tube cover (resume /tmp/ym35/a84 copy of A83 ckpt), then verifier, then certifier.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
echo "== tube $(date +%T) $(grep MemAvailable /proc/meminfo)"
OUT82=/tmp/ym35/a84 WALLCAP=${WC84:-3600} NMAX=24 ./run18.sh a84_tube a84_global_tube.py; tail -1 logs/a84_tube.res; grep -E "TILE_DONE|RUN_DONE|WALLCAP" logs/a84_tube.out
echo TUBE_DONE $(date +%T)
echo "== verify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a84_verify a84_tube_verify.py; tail -1 logs/a84_verify.res; grep VERIFY logs/a84_verify.out | cut -c1-900
echo "== certify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a84_cert a84_tube_certify.py; tail -1 logs/a84_cert.res; grep -E "STAGED|RESIDUALS|CERT|Error|error" logs/a84_cert.out | cut -c1-2500
echo CHAIN84_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
