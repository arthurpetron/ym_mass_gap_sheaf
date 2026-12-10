#!/bin/bash
# wait for the exe65 chain, then psi_lip_e (one heavy job at a time)
R=/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/exe65
while ! grep -q DONE $R/a12.log 2>/dev/null; do sleep 20; done
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a12 && ./run12.sh psilip_exe65 psi_lip_e.py exe65
