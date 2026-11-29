# literature_completion_2026_11_28

Light, stdlib-only recomputation of the quantitative thresholds cited in
`audits/LITERATURE-COMPLETION-2026-11-28.md`.

```
OMP_NUM_THREADS=1 prlimit --as=1073741824 --cpu=7200 python3 -P quant_constants.py
```

Runtime < 1 s. Not a mass-gap certificate. Outputs are in
`quant_constants_output.txt`.
