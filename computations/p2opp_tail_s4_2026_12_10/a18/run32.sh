#!/bin/bash
# A32 commands (one heavy job at a time via run18.sh: 1 GiB AS, 1 thread, nice 19, python -P venv2). rho capped at 0.025 (cq) / 0.028 (ch0).
cd "$(dirname "$0")"; P2=1.5707963267948966
RESUME=1 RESUME_V=31 RHOMAX=0.025 DATA25=$PWD/data28/kcq BTAG=kcq EVERY=5 ./run18.sh admm32_cq admm32.py L31_cq_M0.bin $P2 0 470 cq
DATA25=$PWD/data27/kch0 BTAG=kch0 RHO0=0.02 RHOMAX=0.028 EVERY=5 ./run18.sh admm32_ch0 admm32.py Lch0_pi2.bin $P2 0 660 ch0
