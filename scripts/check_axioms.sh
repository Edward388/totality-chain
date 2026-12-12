#!/bin/sh
# Check Lean files of one folder: each must compile and every `#print axioms` line must say that the theorem
# depends on no axioms. usage (from the repository root): scripts/check_axioms.sh <folder> <file.lean> ...
# (file paths relative to the folder). Exit 1 on an error or an axiom.
set -e
f=$1; shift
cd "$f"
bad=0
for x in "$@"; do
  out=$(lake env lean "$x" 2>&1) || { echo "$f/$x: does not compile"; echo "$out" | head -20; bad=1; continue; }
  n=$(printf '%s\n' "$out" | grep -c "does not depend on any axioms" || true)
  a=$(printf '%s\n' "$out" | grep "depends on axioms" || true)
  if [ -n "$a" ]; then echo "$f/$x: $a"; bad=1; else echo "$f/$x: $n theorems, no axioms"; fi
done
exit $bad
