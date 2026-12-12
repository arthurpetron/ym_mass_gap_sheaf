#!/bin/bash
# A83 (strictly serial, after chain83.sh): cover verifier, then Goal-2 certifier.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain83.sh|a83_global_tube" > /dev/null; do sleep 5; done
echo "== verify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a83_verify a83_tube_verify.py; tail -1 logs/a83_verify.res; grep VERIFY logs/a83_verify.out | cut -c1-900
echo "== certify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a83_cert a83_tube_certify.py; tail -1 logs/a83_cert.res; grep -E "STAGED|RESIDUALS|CERT|Error|error" logs/a83_cert.out | cut -c1-2500
echo CHAIN83B_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
