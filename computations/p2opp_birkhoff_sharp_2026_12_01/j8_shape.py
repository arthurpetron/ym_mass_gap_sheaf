"""(3) Shape of the steered (j8) maximisers from results/steer_j8b.json.  Reports max |q1|,|q2| (span{1,k} test) and the
per-link angles psi_a with z_a = cos psi_a + sin psi_a k.  span{1,k} = U(1)_k = g (j U(1)_i) h with g = r j^{-1}, h = r^{-1},
r = exp(j pi/4) (r i r^{-1} = +-k): a collective (left g, right h) image of the off-diagonal slice j U(1)_i.  NUMERIC + algebra."""
import numpy as np, json
o = json.load(open('results/steer_j8b.json'))[0]; out = {}
for s in 'UV':
    q = np.array(o['sides'][s]['argmax']); q = q / np.linalg.norm(q, axis=1)[:, None]
    out[s] = dict(H=o['sides'][s]['H_kept'], max_q1_q2=float(np.abs(q[:, 1:3]).max()), psi=[float(np.arctan2(x[3], x[0])) for x in q])
def qm(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return np.array([a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2])
r = np.array([np.cos(np.pi / 4), 0, np.sin(np.pi / 4), 0]); rin = r * [1, -1, -1, -1]; jin = np.array([0, 0, -1, 0])
g = qm(r, jin); h = rin; chk = []
for phi in np.linspace(0, 2 * np.pi, 7):
    s_ = np.array([0, 0, np.cos(phi), np.sin(phi)]); z = qm(qm(g, s_), h); chk.append(float(np.abs(z[1:3]).max()))
out['g_slice_h_in_span1k_maxdev'] = max(chk); print(json.dumps(out, indent=1)); json.dump(out, open('results/j8_shape.json', 'w'), indent=1)
