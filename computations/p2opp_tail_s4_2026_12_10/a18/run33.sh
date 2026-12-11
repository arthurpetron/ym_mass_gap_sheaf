#!/bin/bash
# A33 commands (one heavy job at a time via run18.sh: 1 GiB AS, 1 thread, nice 19, python -P venv2).
# ch0: resume from ck32_ch0 with rho clamped immediately to <= 0.015; cp0: cold start L = 0 (no B28_cp0.bin; M = 0), rho0 0.015, rhomax 0.020.
cd "$(dirname "$0")"; P2=1.5707963267948966
RESUME=1 RESUME_V=32 RHOMAX=0.015 DATA25=$PWD/data27/kch0 BTAG=kch0 EVERY=5 ./run18.sh admm33_ch0 admm33.py Lch0_pi2.bin $P2 0 600 ch0
DATA25=$PWD/data27/kcp0 BTAG=kcp0 RHO0=0.015 RHOMAX=0.020 EVERY=5 ./run18.sh admm33_cp0 admm33.py zero $P2 0 830 cp0
