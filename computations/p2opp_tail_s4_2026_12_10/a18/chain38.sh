#!/bin/bash
# A38: resume p = 3 IN PLACE from /tmp/ym35/p3 (Z_j, U_j state of A37), rho = 0.025 cap 0.025, checks every 2 it (best witness saved at every check)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; source /workspace/ym_tmgap_2026-11-15/venv2/bin/activate
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
bash mon38.sh > mon38.log 2>&1 & MON=$!
( ulimit -v 1048576; RESUME_FROM=3 RESUME_RHO=0.025 RHOMAX=0.025 EVERY=2 nice -n 19 python3 -P joint38.py 3 ${BUDGET:-560} > joint38_p3.log 2>&1 )
kill $MON; echo DONE >> mon38.log
