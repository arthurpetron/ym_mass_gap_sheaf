# wrapper: run a script via runpy and append CPU/RSS at exit
import sys, runpy, resource, time, atexit
t0 = time.process_time()
def fin():
    r = resource.getrusage(resource.RUSAGE_SELF)
    print("RUNLOG cpu %.1f s peak_rss %d MB" % (time.process_time() - t0, r.ru_maxrss // 1024), flush=True)
atexit.register(fin)
script = sys.argv[1]; sys.argv = sys.argv[1:]
runpy.run_path(script, run_name="__main__")
