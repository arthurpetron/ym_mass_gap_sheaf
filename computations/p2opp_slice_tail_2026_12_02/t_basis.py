import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
B, r = sparse_moment_basis(); print(len(B), 'resid', r, 'nnz', [int((np.abs(b) > 0).sum()) for b in B][:20], sum(int((np.abs(b) > 0).sum()) for b in B))
