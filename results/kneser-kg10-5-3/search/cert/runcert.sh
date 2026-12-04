#!/bin/bash
# Run part p of the certified q=13 search: prover output is piped straight into the checker.
# Usage: cert/runcert.sh q mode p nparts   (from search/)
q=$1; mode=$2; p=$3; np=$4
d=../logs/cert_q${q}_m${mode}; mkdir -p $d
t0=$(date +%s)
LPDEPTH=99 ./fast7 $q $mode 4 $p $np 4 2> $d/prover_$p.log | ./cert/certcheck $q $mode 4 4 > $d/check_$p.log 2>&1
st=("${PIPESTATUS[@]}")
echo "prover_exit ${st[0]} checker_exit ${st[1]} wall $(( $(date +%s) - t0 )) s" >> $d/check_$p.log
