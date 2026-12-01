#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f queue_grid.sh >/dev/null; do sleep 20; done
./run_capped.sh p1_sanity p1_sanity.py
./run_capped.sh base_P2adj_S3 base_gaps.py P2adj 3 2*np.pi
