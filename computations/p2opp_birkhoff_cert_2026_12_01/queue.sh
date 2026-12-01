#!/bin/bash
# run spec_j*.json, at most 3 concurrently, each via run_capped.sh (1 GiB AS, 20 CPU-min, nice 19, pause if MemAvailable<15%)
cd "$(dirname "$0")"
for f in spec_j*.json; do
  nm=${f%.json}; nm=${nm#spec_}
  while [ $(pgrep -fc "svd_sup.py spec_j") -ge 3 ]; do sleep 20; done
  ./run_capped.sh box_$nm svd_sup.py $f $nm &
  sleep 5
done
wait
