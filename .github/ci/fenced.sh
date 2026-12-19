#!/usr/bin/env bash
# Try to join the build cgroup and log host RAM and swap use every two minutes.
set -euo pipefail
if [ -d /sys/fs/cgroup/lean-build ]; then
  echo $$ | sudo tee /sys/fs/cgroup/lean-build/cgroup.procs > /dev/null || echo "::warning::not fenced"
fi
( while sleep 120; do
    free -m | awk 'NR==2 {r=$3"/"$2} NR==3 {s=$3} END {print "[memory] RAM used " r " MiB, swap used " s " MiB"}'
  done ) &
logger=$!
trap 'kill "$logger" 2> /dev/null || true' EXIT
"$@"
