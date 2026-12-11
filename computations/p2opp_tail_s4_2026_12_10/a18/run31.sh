#!/bin/bash
# A31 commands (one heavy job at a time via run18.sh: 1 GiB AS, 1 thread, nice 19, python -P venv2). Warm start from A30 witnesses; rho in [5e-4, 0.04].
cd "$(dirname "$0")"; P2=1.5707963267948966
DATA25=$PWD/data28/kcq BTAG=kcq RHO0=0.028 EVERY=5 ./run18.sh admm31_cq admm31.py L30_cq_M0.bin $P2 0 600 cq Y30_cq_M0.bin
DATA25=$PWD/data27/kc00 BTAG=kc00 RHO0=0.028 EVERY=5 ./run18.sh admm31_c00 admm31.py L30_c00_M0.bin $P2 0 640 c00 Y30_c00_M0.bin
# resume either run later from its (Z, U, rho) checkpoint:  RESUME=1 DATA25=... BTAG=... ./run18.sh NAME admm31.py <same args>
