#!/bin/bash
lake build "$@" > o.log 2>&1; r=$?
grep -A28 "error" o.log | grep -v "^trace:" | cut -c1-700 | head -220
tail -2 o.log | cut -c1-200
exit $r
