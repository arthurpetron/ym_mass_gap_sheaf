#!/bin/bash
while pgrep -f "k3_mk.sh c68" >/dev/null; do sleep 20; done
if [ "$(tail -n1 results/k3/c68/chain.log)" = CERTIFIED ]; then C=0.68; W=c68; else C=0.70; W=c70; fi
for S0 in 1 2 3; do ./k3_mk.sh s${S0}c${C#0.} $S0 $C s${S0}c9178; done
./run_capped.sh psi_transport_$W psi_transport.py $W 0,0.005,0.01,0.02,0.05,0.1,0.2
