#!/usr/bin/env bash
# Remove preinstalled tools to make room for the build and add 12 GiB of swap.
# The space recovered depends on the runner image.
set -euo pipefail
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL /usr/local/share/boost
sudo docker image prune --all --force > /dev/null || true
sudo fallocate -l 12G /mnt/swapfile
sudo chmod 600 /mnt/swapfile
sudo mkswap /mnt/swapfile > /dev/null
sudo swapon /mnt/swapfile
df -h /
free -h
# Request reclaim and throttling above total RAM minus 1.5 GiB for the build
# group. This soft threshold aims to leave room for the runner.
# (The first run of this workflow lost its runner when the build used all of the memory.)
total_kb=$(awk '/^MemTotal:/ {print $2}' /proc/meminfo)
echo +memory | sudo tee /sys/fs/cgroup/cgroup.subtree_control > /dev/null 2>&1 || true
if sudo mkdir -p /sys/fs/cgroup/lean-build 2> /dev/null &&
   echo "$(( (total_kb - 1536 * 1024) * 1024 ))" | sudo tee /sys/fs/cgroup/lean-build/memory.high > /dev/null; then
  echo "memory.high: $(( total_kb / 1024 - 1536 )) MiB for the build"
else
  echo "::warning::could not create the memory fence; the build runs without it"
fi
