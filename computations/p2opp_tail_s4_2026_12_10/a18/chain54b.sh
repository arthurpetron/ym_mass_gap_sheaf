#!/bin/bash
# A54 follow-up, gated on chain54.sh (zero overlap): texb at (pi/4, -pi/4) then a54_sym2.py.  ulimit 1 GiB, 1 thread, nice 19.
set -u; cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f chain54.sh > /dev/null; do sleep 5; done
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1; PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3; ulimit -v 1048576
mkdir -p /tmp/ym35/a54/p10; echo "BUILD p10 $(date +%T)"
A18DATA=/tmp/ym35/a54/p10 TA=-0.7853981633974483 TB=-2.356194490192345 nice -n 19 $PY -P texb22.py 4 > /tmp/ym35/a54/p10.log 2>&1; echo rc $?
nice -n 19 $PY -P a54_sym2.py > /tmp/ym35/a54/sym2.log 2>&1; echo rc $?; echo CHAIN54B_DONE $(date +%T)
