#!/bin/sh
# Build everything, then recheck the three main theorems with the kernel.
set -e
cd "$(dirname "$0")/.."
lake build
for t in halting_reduction efficient_verifier mipstar_eq_re; do
  lake env lean --run scripts/Recheck.lean Statements $t
done
