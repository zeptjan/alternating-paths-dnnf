#!/bin/sh
set -eu
cd "$(dirname "$0")"
[ ! -f SHA256SUMS ] || sha256sum --quiet -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r lean checks "$tmp/"
if [ -f evidence/replay.txt ]; then cp evidence/replay.txt "$tmp/reference"; fi
cp evidence/axioms.txt "$tmp/expected_axioms"
cd "$tmp"
(
cd lean
export LEAN_PATH=.
lean --version | cut -d, -f1 | grep 'version 4.26.0'
for m in Base Sets Degree Forward Sharp Components Extremal Boundary Blocks Arithmetic Extension; do
  echo "Building $m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean -DwarningAsError=true Audit.lean > ../axioms
python3 -B - <<'PY'
import re
from pathlib import Path
decls={s.split()[-1] for s in Path('Audit.lean').read_text().splitlines() if s.startswith('#print axioms')}
lines=Path('../axioms').read_text().splitlines()
seen=set()
for line in lines:
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",line)
    if m is None or m[1] not in decls: raise ValueError(line)
    if m[2] and set(m[2].split(', '))-{'propext','Quot.sound','Classical.choice'}: raise ValueError(line)
    seen.add(m[1])
if len(seen)!=84 or seen!=decls: raise ValueError(len(seen))
print('Axiom audit passed for',len(seen),'named theorems')
PY
cd ../checks
for file in independent finite; do
  g++ -std=c++17 -O3 "$file.cpp" -o "$file"
  "./$file"
done
for file in pairs test blocks budgets original_packing; do
  echo "Running $file"
  python3 -B -c 'import sys; sys.exit(int(not __debug__))'
  python3 -B "$file.py"
done
) > actual
cat actual
if grep -q sorryAx actual; then exit 1; fi
if [ -f reference ]; then diff -u reference actual; fi
diff -u expected_axioms axioms
