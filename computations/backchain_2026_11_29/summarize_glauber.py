"""Summarize glauber_relax*_output.txt: per run and observable, the upper bounds -ln rho(t)/t at
t = 4, 8, 16 and the late slope s(8,16) = ln(rho8/rho16)/8 (an estimate of the slowest coupled
rate), with 1-sigma errors from the 10-bin errors (linear propagation; only when rho > 2 sigma).
Usage: python3 -P summarize_glauber.py FILE..."""
import sys, re, math
for fn in sys.argv[1:]:
    print(f"=== {fn}")
    hdr = None
    for line in open(fn):
        if line.startswith('# ') and 'coupling=' in line:
            m = re.search(r"# (\w+) coupling=([\d.]+) L=(\d+).*KH=(\d+)", line)
            hdr = f"{m.group(1)} c={float(m.group(2)):.4f} L={m.group(3)} KH={m.group(4)}"
            continue
        m = re.match(r"(\w+)\s+(k0|kmin)\s+(.*)", line)
        if not m or hdr is None: continue
        vals = {}
        for t, r, e in re.findall(r"t=([\d.]+):rho=(-?[\d.]+)\+-([\d.nan]+)", m.group(3)):
            vals[float(t)] = (float(r), float(e) if e != 'nan' else float('nan'))
        def ub(t):
            r, e = vals[t]
            if r <= 2*e or r <= 0: return "  unres."
            return f"{-math.log(r)/t:6.3f}±{e/(r*t):.3f}"
        r8, e8 = vals[8]; r16, e16 = vals[16]
        if r8 > 2*e8 and r16 > 2*e16 and r16 > 0:
            s = math.log(r8/r16)/8; es = math.hypot(e8/r8, e16/r16)/8
            sl = f"{s:6.3f}±{es:.3f}"
        else:
            sl = "  unres."
        r4, e4 = vals[4]
        if r4 > 2*e4 and r8 > 2*e8:
            s48 = math.log(r4/r8)/4; e48 = math.hypot(e4/r4, e8/r8)/4; sl48 = f"{s48:6.3f}±{e48:.3f}"
        else: sl48 = "  unres."
        r2, e2 = vals[2]
        if r2 > 2*e2 and r4 > 2*e4:
            s24 = math.log(r2/r4)/2; e24 = math.hypot(e2/r2, e4/r4)/2; sl24 = f"{s24:6.3f}±{e24:.3f}"
        else: sl24 = "  unres."
        print(f"{hdr:28s} {m.group(1):7s} {m.group(2):4s} ub(4)={ub(4)} ub(8)={ub(8)} ub(16)={ub(16)}  slope(2,4)={sl24}  slope(4,8)={sl48}  slope(8,16)={sl}")
