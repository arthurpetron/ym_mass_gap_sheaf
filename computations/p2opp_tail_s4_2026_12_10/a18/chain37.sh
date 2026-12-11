#!/bin/bash
# A37: p = 3 warm start from /tmp/ym35/p2 (Z_j, U_j kept; L_2 = 0 in spirit), rho = 0.025 cap 0.025
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; source /workspace/ym_tmgap_2026-11-15/venv2/bin/activate
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
bash mon37.sh > mon37.log 2>&1 & MON=$!
( ulimit -v 1048576; RESUME_FROM=2 RESUME_RHO=0.025 RHOMAX=0.025 nice -n 19 python3 -P joint37.py 3 ${BUDGET:-780} > joint37_p3.log 2>&1 )
kill $MON; echo DONE >> mon37.log
