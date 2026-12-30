#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
CXX="${CXX:-g++}"
"$CXX" -std=c++17 -O3 -fPIC -shared capas.cpp -o calc.so
"$CXX" -std=c++17 -O3 -fPIC -shared pre.cpp multirow.cpp -o multirow.so
"$CXX" -std=c++17 -O3 -fPIC -shared pre12.cpp multirow12.cpp -o libclipped.so
"$CXX" -std=c++17 -O3 -fPIC -shared coarse16.cpp -o coarse16.so
