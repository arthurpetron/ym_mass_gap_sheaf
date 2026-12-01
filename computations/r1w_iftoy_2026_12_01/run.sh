#!/bin/bash
# usage: run.sh script.py  -> script_output.txt ; limits: 1 GiB AS, 20 CPU-min, 1 thread, python -P
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
b=$(basename $1 .py)
{ time nice -n 19 prlimit --as=1073741824 --cpu=1200 /workspace/ym_tmgap_2026-11-15/venv2/bin/python -P "$@" > ${b}_output.txt 2>&1; } 2> ${b}_time.txt
