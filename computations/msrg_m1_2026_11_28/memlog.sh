#!/bin/bash
# log free CPU/RAM every 60 s while PID $1 runs
while kill -0 $1 2>/dev/null; do echo "$(date '+%H:%M:%S') $(awk '/MemAvailable/{print $2/1024 " MB avail"}' /proc/meminfo) load $(cut -d' ' -f1 /proc/loadavg)" >> memlog.txt; sleep 60; done
