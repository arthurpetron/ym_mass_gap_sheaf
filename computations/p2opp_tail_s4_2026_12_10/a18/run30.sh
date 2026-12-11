#!/bin/bash
# A30 commands (one heavy job at a time via run18.sh: 1 GiB AS, 1 thread, nice 19, python -P venv2).
cd "$(dirname "$0")"; P2=1.5707963267948966
python3 sanity30.py      # tiny sign-convention check -> sanity30.json
DATA25=$PWD/data27/kc00 BTAG=kc00 ./run18.sh admm30_c00 admm30.py Lc00_pi2.bin $P2 0 640 c00 Y29_c00_M1.bin
DATA25=$PWD/data28/kcq BTAG=kcq RHO0=0.028 ./run18.sh admm30_cq admm30.py Lcq_pi2.bin $P2 0 500 cq
