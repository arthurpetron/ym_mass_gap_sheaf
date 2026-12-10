#!/bin/bash
# wait for the exe62 chain; if certified, psi_lip_e on exe62 (one heavy job at a time)
R=/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/exe62
while ! grep -q DONE $R/a12.log 2>/dev/null; do sleep 30; done
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a12
cp $R/a12.log a12_exe62.log; cp $R/verify_admm.json verify_exe62.json
if grep -q "'certified': True" $R/a12.log; then ./run12.sh psilip_exe62 psi_lip_e.py exe62; fi
echo ALLDONE >> a12_exe62.log
