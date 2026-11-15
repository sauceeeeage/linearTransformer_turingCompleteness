#!/bin/zsh
# Usage: Scratch/build.sh <Module.Name>   -- build one module, print only diagnostics
cd "$(dirname "$0")/.." && lake build "$@" 2>&1 | grep -v "^✔\|^trace:\|Replayed\|^ℹ" | cut -c1-2000 | tail -${TAILN:-80}
