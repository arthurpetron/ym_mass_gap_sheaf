import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from network import *
from half_square import su2_half
# L=1 half-square via Net must reproduce half_square: K = w^{3 cas}, M = f
S = 8
net = Net(S, 1); net.add_link_kin(0); net.add_vertex([(0, 'row')]); net.add_vertex([(0, 'col')])
net.add_pot(fmat(S), 0)
ev, Jl, _ = top_eigs(net, k=6)
print('Net L=1:', ev / ev[0], Jl)
ev2, Jl2, *_ = su2_half(S)
print('dense  :', ev2[:6] / ev2[0])
# pair vertex test: L=2 chain with vertex (col of 0,row of 1): check K^{1/2} symmetric, PSD, commutes with total gen
net = Net(4, 2); A = pair_vertex(4, [(0, 'col'), (1, 'row')], power=0.5)
print('pair sym', abs(A - A.T).max(), 'nnz', A.nnz)
x = np.random.default_rng(0).standard_normal(net.d ** 2)
net.add_vertex([(0, 'col'), (1, 'row')])
y1 = net.Khalf(net.total_gen(x.reshape(net.d, net.d), 2)); y2 = net.total_gen(net.Khalf(x.reshape(net.d, net.d)), 2)
print('[K, Jtot_z]', np.abs(y1 - y2).max())
# a vertex rotation at the shared vertex = gauge rotation: K commutes with the vertex generator itself too
