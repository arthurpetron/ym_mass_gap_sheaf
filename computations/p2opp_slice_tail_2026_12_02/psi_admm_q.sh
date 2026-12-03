#!/bin/bash
while pgrep -f psi_cover_q.sh >/dev/null; do sleep 15; done
./run_capped.sh psi_admm_c68_0.06 psi_admm.py c68 0.06 1000
