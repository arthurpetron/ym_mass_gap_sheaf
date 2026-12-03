#!/bin/bash
for T in c68 s1c68 s2c68 s3c68; do
  [ -f results/k3/$T/psi_lip.json ] || ./run_capped.sh psi_lip_$T psi_lip.py $T
  ./run_capped.sh psi_tr_$T psi_transport.py $T 0,0.008,0.016,0.024,0.03,0.035,0.04
done
