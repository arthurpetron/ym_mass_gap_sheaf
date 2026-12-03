import numpy as np, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elimk import single_Y, Q1
Ys, dl, conj = single_Y(); nnz = np.array([Y.nnz for Y in Ys])
for k in (3, 4):
    Qf = np.zeros(1, int)
    for _ in range(k): Qf = (Qf[:, None] + Q1[None, :]).ravel()
    bs = [int((Qf == q).sum()) for q in sorted(set(Qf))]
    M = np.array(np.meshgrid(*[np.arange(55)] * k, indexing='ij')).reshape(k, -1).T if k == 3 else None
    if k == 3:
        M = M[dl[M].sum(1) == 0]; nz = np.prod(nnz[M], 1)
        print(k, 'blocks', bs, 'sum nb^2', sum(b * b for b in bs), 'svec real', sum((2*b)*(2*b+1)//2 for b in bs), 'invariant M', len(M), 'nnz total ~', nz.sum() * 2)
    else:
        print(k, 'blocks', bs[:5], '... max', max(bs), 'sum nb^2', sum(b * b for b in bs))
