#!/bin/bash
cd "$(dirname "$0")"
./run_capped.sh p2opp_grid_a p2opp_grid.py 2 0 6
./run_capped.sh p2opp_grid_b p2opp_grid.py 2 6 12
./run_capped.sh p2opp_grid_c p2opp_grid.py 2 12 17
./run_capped.sh p2opp_sens p2opp_sens.py
./run_capped.sh p2opp_switch p2opp_switch.py
./run_capped.sh base_P2adj base_gaps.py P2adj 2
./run_capped.sh birkhoff8_mc birkhoff8_mc.py
