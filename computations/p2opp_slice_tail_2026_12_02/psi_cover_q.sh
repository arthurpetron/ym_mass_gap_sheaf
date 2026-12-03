#!/bin/bash
while pgrep -f psi_queue.sh >/dev/null; do sleep 15; done
for T in c68 s1c68 s2c68 s3c68; do ./run_capped.sh psi_cover_$T psi_cover.py $T 0.3; done
