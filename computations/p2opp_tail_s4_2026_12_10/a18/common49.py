import numpy as np, json, os, math, time, resource
HERE = '/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18'
off = np.load(HERE + '/data27/tc00/texb_SP4_off.npy'); tot = int(off[-1])
B = [json.loads(l) for l in open('/tmp/ym35/a47/blk.jsonl')]; B.sort(key=lambda x: x['b']); NB = len(B)
B00 = max(range(NB), key=lambda b: B[b]['mids'][0]['l0']); C0 = 0.715; WN2 = 4.111428885058031
F = open('/tmp/ym35/a47/Aq.bin', 'rb')
def load(b):
    m = B[b]['m']; A = []
    for q in range(7):
        F.seek((q * tot + int(off[b])) * 16); A.append(np.frombuffer(F.read(m * m * 16), np.complex128).reshape(m, m).copy())
    return A
def Tz(A, z):
    X = A[0].astype(complex)
    for q in range(1, 7): X = X + A[q] * np.exp(1j * q * z) + A[q].conj().T * np.exp(-1j * q * z)
    return X
def res(tag):
    r = resource.getrusage(resource.RUSAGE_SELF); ma = int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
    print('RES', tag, 'cpu', round(r.ru_utime, 1), 'maxrss_MiB', round(r.ru_maxrss / 1024), 'memavail_MiB', ma, flush=True)
