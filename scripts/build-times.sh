#!/usr/bin/env bash
# Run `lake build`, keep its whole output in LOG, then print the 15 slowest project modules of that
# build and the critical path: the import chain of the project's modules with the largest sum of
# Lake's reported module times (a lower bound for the wall time of the build, whatever the number of
# cores). A module Lake did not rebuild (or replayed from the artifact cache) counts as 0 s.
# Usage: scripts/build-times.sh LOG [lake build arguments...]
# Exit status: that of `lake build`.
set -uo pipefail
cd "$(dirname "$0")/.."
if [ $# -lt 1 ]; then echo "usage: $0 LOG [lake build arguments...]" >&2; exit 2; fi
log=$1; shift
lake build "$@" 2>&1 | tee "$log"
rc=${PIPESTATUS[0]}
python3 -I - "$log" <<'PY'
import re, sys, pathlib
times = {}
for line in open(sys.argv[1], errors='replace'):
    m = re.match(r'^\S+ \[\d+/\d+\] Built (IntegerFactorization(?:\.\w+)*)(?: \(([\d.]+)(ms|s)\))?\s*$', line)
    if m:
        t = float(m.group(2) or 0) / (1000 if m.group(3) == 'ms' else 1)
        times[m.group(1)] = t
root = pathlib.Path('.')
def path_of(mod): return root / (mod.replace('.', '/') + '.lean')
imports = {}
def imps(mod):
    if mod not in imports:
        p = path_of(mod)
        imports[mod] = [m for m in re.findall(r'^(?:public\s+)?import\s+(IntegerFactorization[\w.]*)',
                                              p.read_text(), re.M)] if p.exists() else []
    return imports[mod]
best = {}
def cp(mod):
    if mod not in best:
        best[mod] = (0.0, None)   # guards against cycles
        top = (0.0, None)
        for d in imps(mod):
            r = cp(d)[0]
            if r > top[0] or top[1] is None: top = (r, d)
        best[mod] = (times.get(mod, 0.0) + top[0], top[1])
    return best[mod]
print(f'\n== {len(times)} project modules built; sum of module times {sum(times.values()):.0f} s')
print('== 15 slowest modules')
for mod, t in sorted(times.items(), key=lambda kv: -kv[1])[:15]:
    print(f'{t:8.1f} s  {mod}')
if times:
    start = max(times, key=lambda m: cp(m)[0])
    chain = []
    m = start
    while m is not None:
        chain.append(m); m = best[m][1]
    print(f'== critical path: {cp(start)[0]:.0f} s over {len(chain)} modules (top to bottom)')
    for m in chain:
        print(f'{times.get(m, 0.0):8.1f} s  {m}')
PY
exit "$rc"
