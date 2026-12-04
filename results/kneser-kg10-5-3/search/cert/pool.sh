#!/bin/bash
# Run from search/. Worker: take the next unclaimed part of the certified q=13 Case A run (mkdir lock) until none are left.
cd "$(dirname "$0")/.."
mkdir -p ../logs/cert_q13_m0/locks
for p in $(seq 0 99); do
  mkdir ../logs/cert_q13_m0/locks/$p 2>/dev/null || continue
  ./cert/runcert.sh 13 0 $p 100
done
