#!/bin/bash
# run certify_point.py over grid_jobs.json, at most 4 concurrent, each via run_capped.sh
cd "$(dirname "$0")"
N=$(python3 -c "import json;print(len(json.load(open('grid_jobs.json'))))")
for k in $(seq 0 $((N-1))); do
  while [ $(pgrep -fc "certify_point.py") -ge 4 ]; do sleep 15; done
  pts=$(python3 -c "import json;print(json.dumps(json.load(open('grid_jobs.json'))[$k]))")
  ./run_capped.sh grid_$k certify_point.py "$pts" grid_$k 0.69 &
  sleep 3
done
wait
