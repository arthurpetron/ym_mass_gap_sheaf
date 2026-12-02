#!/bin/bash
# worker k of 3: centres a<=b on {-0.24..0.24 step 0.03}, round-robin; skip done
k=$1; i=0
for ia in $(seq 0 16); do for ib in $(seq $ia 16); do
  if [ $((i % 3)) = $k ]; then a=$(python3 -c "print(round(-0.24+0.03*$ia,2))"); b=$(python3 -c "print(round(-0.24+0.03*$ib,2))")
    tag=c_${ia}_${ib}; [ -f results/tube3/$tag.json ] || ./run_capped.sh t3_$tag tube3.py $a $b 0.69 $tag 80 >/dev/null 2>&1
  fi; i=$((i+1)); done; done
