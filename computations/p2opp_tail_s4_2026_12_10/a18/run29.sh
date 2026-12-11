#!/bin/bash
# A29 commands (run one at a time via run18.sh: 1 GiB AS, 1 thread, nice 19, python -P).
cd "$(dirname "$0")"; P2=1.5707963267948966
DATA25=$PWD/data27/kc00 BTAG=kc00 ./run18.sh admm29_c00 admm29.py Lc00_pi2.bin $P2 1.0 520 c00            # rhof=0.05 (json renamed *_rhof0.05)
python3 -c "import numpy as np; np.zeros((2744,2744)).tofile('data28/kcq/L0.bin')"
DATA25=$PWD/data28/kcq BTAG=kcq TAG=cq_pi2 ./run18.sh solve29_cq solve25.py k:L0.bin $P2 25 Lcq_pi2
DATA25=$PWD/data27/kc00 BTAG=kc00 RHOF=0.005 ./run18.sh admm29_c00b admm29.py Lc00_pi2.bin $P2 1.0 400 c00  # json renamed *_rhof0.005
