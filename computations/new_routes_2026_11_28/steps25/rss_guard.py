# hard RSS guard (1120G): abort if resident set exceeds the cap.
import sys
CAP_MB=85
def rss_mb():
    with open('/proc/self/status') as f:
        for line in f:
            if line.startswith('VmRSS:'): return int(line.split()[1])/1024.0
    return 0.0
def guard(tag=''):
    r=rss_mb()
    if r>CAP_MB:
        sys.stdout.write("RSS GUARD: %.1f MB > %d MB at %s -- aborting\n"%(r,CAP_MB,tag)); sys.stdout.flush()
        raise SystemExit(3)
    return r
