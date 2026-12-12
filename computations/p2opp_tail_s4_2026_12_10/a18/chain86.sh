#!/bin/bash
# A86 (strictly serial): surgical split of target leaves (ckpt /tmp/ym35/a86 copy of A85), then verifier, certifier.  usage: TARGETS=... TAG=r1 ./chain86.sh
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
echo "== split $TAG $(date +%T) $(grep MemAvailable /proc/meminfo) targets $TARGETS"
OUT82=/tmp/ym35/a86 WALLCAP=7200 NMAX=24 TARGETS=$TARGETS MODE=${MODE:-pair} ./run18.sh a86_split_$TAG a86_split.py; tail -1 logs/a86_split_$TAG.res; grep -E "PLAN|SPLIT_DONE|RUN_DONE|Error" logs/a86_split_$TAG.out | cut -c1-600
echo "== verify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a86_verify_$TAG a86_tube_verify.py; tail -1 logs/a86_verify_$TAG.res; grep -E "VERIFY|Error" logs/a86_verify_$TAG.out | cut -c1-1200
echo "== certify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a86_cert_$TAG a86_tube_certify.py; tail -1 logs/a86_cert_$TAG.res; grep -E "RESIDUALS|CERT|Error|error" logs/a86_cert_$TAG.out | cut -c1-2500
echo CHAIN86_DONE $TAG $(date +%T) $(grep MemAvailable /proc/meminfo)
