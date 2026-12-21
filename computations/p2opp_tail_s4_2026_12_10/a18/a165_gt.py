"""A165 (a165_gt.py): assemble transported Gt(KD, J*pi/32) on the fly and write to OUTG. U(1)-false."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import Gt, sv
KD = os.environ['KD']; J = int(os.environ['J']); OUTG = os.environ['OUTG']
G = Gt(KD, J * math.pi / 32.0)
sv(OUTG, G)
print(f"GT J={J} maxabs={float(abs(G).max()):.6e} trace={float(G.trace()):.6e}", flush=True)
