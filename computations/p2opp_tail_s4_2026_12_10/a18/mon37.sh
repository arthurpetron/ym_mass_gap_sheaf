#!/bin/bash
# A37 resource monitor: MemAvailable, VmRSS of the A36 job, load, free disk every 15 s
while true; do pid=$(pgrep -f "joint37.py|deriv37.py" | head -1); rss=$( [ -n "$pid" ] && grep VmRSS /proc/$pid/status | awk '{print $2}'); echo "$(date +%T) MemAvail_kB=$(grep MemAvailable /proc/meminfo | awk '{print $2}') rss_kB=$rss load=$(cut -d' ' -f1 /proc/loadavg) wsfree=$(df --output=avail -h /workspace | tail -1) tmpfree=$(df --output=avail -h /tmp | tail -1)"; sleep 15; done
