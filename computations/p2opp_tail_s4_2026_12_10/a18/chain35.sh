#!/bin/bash
# A35 chain: one heavy job at a time
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; source /workspace/ym_tmgap_2026-11-15/venv2/bin/activate
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
bash mon35.sh > mon35.log 2>&1 & MON=$!
( ulimit -v 1048576; nice -n 19 python3 -P joint35.py 1 ${B1:-480} > joint35_p1.log 2>&1 )
( ulimit -v 1048576; nice -n 19 python3 -P joint35.py 2 ${B2:-540} > joint35_p2.log 2>&1 )
kill $MON; echo DONE >> mon35.log
