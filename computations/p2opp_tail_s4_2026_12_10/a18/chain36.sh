#!/bin/bash
# A36: trig-2 G' diagnostic, then p = 2 resume (in place from /tmp/ym35/p2, rho = 0.025 cap 0.025)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; source /workspace/ym_tmgap_2026-11-15/venv2/bin/activate
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
bash mon36.sh > mon36.log 2>&1 & MON=$!
( ulimit -v 1048576; nice -n 19 python3 -P trig36.py > trig36.log 2>&1 )
( ulimit -v 1048576; RESUME_FROM=2 RESUME_RHO=0.025 RHOMAX=0.025 nice -n 19 python3 -P joint36.py 2 ${BUDGET:-640} > joint36_p2.log 2>&1 )
kill $MON; echo DONE >> mon36.log
