#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
python3 exact_infinite_check.py 10000000
c++ -O3 -std=c++17 finite_probe.cpp -o "$temp/finite_probe"
"$temp/finite_probe" 10000000 > "$temp/unsupported.log"
python3 verify_paths.py "$temp/unsupported.log"
