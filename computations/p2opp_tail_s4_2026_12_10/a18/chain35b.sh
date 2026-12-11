#!/bin/bash
# chain35b (after the LS-init p=2 run stalled with Z = 0): p = 2 warm-started from the p = 1 (Z_j, U_j, rho = 0.025)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; source /workspace/ym_tmgap_2026-11-15/venv2/bin/activate
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
bash mon35.sh > mon35b.log 2>&1 & MON=$!
( ulimit -v 1048576; WARM=1 WARM_RHO=0.025 OTAG=w nice -n 19 python3 -P joint35.py 2 400 > joint35_p2w.log 2>&1 )
kill $MON; echo DONE >> mon35b.log
