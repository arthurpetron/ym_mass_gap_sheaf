import re, sys
rows = []
for line in open(sys.argv[1]):
    if not line.startswith('RESULT'): continue
    d = dict(re.findall(r'(\w+)=([^ ]+)', line)); g = line.split()[1]
    rows.append((g, d))
print('| group | L | tau | bc | B | dB | dB/B | Y_GI | Y_INT | Y_PEN | K_PEN=Y_PEN*B/dB | cpu s | RSS MiB |')
print('|---|---|---|---|---|---|---|---|---|---|---|---|---|')
tot = 0; mx = 0
for line in open(sys.argv[1]):
    if not line.startswith('RESULT'): continue
    m = re.search(r'RESULT (\w+) L=(\d+) tau=(\d+) bc=(\w+) \|B\|=(\d+) \|dB\|=(\d+)', line)
    g, L, t, bc, B, dB = m.groups(); B = int(B); dB = int(dB)
    d = dict(re.findall(r'(Y_GI|Y_INT|Y_PEN|cpu|maxrss)=([^ ]+)', line))
    ypen = float(d['Y_PEN'].split('+-')[0])
    cpu = float(d['cpu'].rstrip('s')); rss = float(d['maxrss'].strip().rstrip('MiB')); tot += cpu; mx = max(mx, rss)
    print(f"| {g} | {L} | {t} | {bc} | {B} | {dB} | {dB/B:.2f} | {d['Y_GI'].replace('+-',' ± ')} | {d['Y_INT'].replace('+-',' ± ')} | {d['Y_PEN'].replace('+-',' ± ')} | {ypen*B/dB:.2f} | {cpu:.0f} | {rss:.0f} |")
print(f"\nTotal CPU {tot:.0f} s ({tot/60:.1f} min), peak RSS {mx:.0f} MiB.")
