#!/bin/bash
# A28 chain d (after chain c): sym28 psi-transport search (re-run with real/imag split matvecs).
cd "$(dirname "$0")"; D=$PWD
while [ ! -f logs/chain28c.done ]; do sleep 3; done
./run18.sh sym28 sym28.py $D/data27/kc00:kc00,$D/data27/kch0:kch0,$D/data25/kr1:kr1
echo done > logs/chain28d.done
