import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a95_common import *
Q = C25.Q; print(Q.shape, 'nnz frac', (np.abs(Q) > 1e-12).mean(), 'col nnz min/max', (np.abs(Q) > 1e-12).sum(0).min(), (np.abs(Q) > 1e-12).sum(0).max(), 'NB', C25.NB, 'npl', C25.npl)
print('distinct |Q| vals', np.unique(np.round(np.abs(Q[np.abs(Q) > 1e-12]), 6))[:10])
