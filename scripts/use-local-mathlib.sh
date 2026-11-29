#!/usr/bin/env bash
# Optional local shortcut: build against an existing, already built Mathlib checkout instead of
# cloning Mathlib and its dependencies into .lake/packages.
#
# Writes .lake/package-overrides.json, Lake's own per-workspace override file (read by
# `Workspace.materializeDeps`, Lake/Load/Resolve.lean), with a `path` entry for mathlib and for
# each package of Mathlib's manifest, pointing at the existing checkouts. Nothing under the
# Mathlib checkout is modified. Delete .lake/package-overrides.json to go back to the git
# dependencies of lake-manifest.json.
#
# Usage: scripts/use-local-mathlib.sh [MATHLIB_DIR]   (default: $HOME/src/mathlib4)
# The checkout must be at the revision lake-manifest.json pins for mathlib, with its
# dependencies in MATHLIB_DIR/.lake/packages (as `lake build` in MATHLIB_DIR leaves them).
set -euo pipefail
cd "$(dirname "$0")/.."
MATHLIB_DIR="$(cd "${1:-$HOME/src/mathlib4}" && pwd -P)"
mkdir -p .lake
python3 -I - "$MATHLIB_DIR" <<'EOF'
import json, os, sys
mdir = sys.argv[1]
ours = json.load(open('lake-manifest.json'))
theirs = json.load(open(os.path.join(mdir, 'lake-manifest.json')))
want = {p['name']: p for p in ours['packages']}

def head(d):
    g = os.path.join(d, '.git')
    if os.path.isfile(g):
        g = os.path.join(d, open(g).read().split(':', 1)[1].strip())
    h = open(os.path.join(g, 'HEAD')).read().strip()
    if h.startswith('ref: '):
        h = open(os.path.join(g, h[5:])).read().strip()
    return h

entries = []
for name, d in [('mathlib', mdir)] + [
        (p['name'], os.path.join(mdir, '.lake', 'packages', p['name']))
        for p in theirs['packages']]:
    if name not in want:
        sys.exit(f'{name}: not in lake-manifest.json')
    if head(d) != want[name]['rev']:
        sys.exit(f'{name}: {d} is at {head(d)}, lake-manifest.json pins {want[name]["rev"]}')
    entries.append({'type': 'path', 'scope': want[name]['scope'], 'name': name,
                    'manifestFile': want[name]['manifestFile'],
                    'inherited': want[name]['inherited'], 'dir': d,
                    'configFile': want[name]['configFile']})
missing = set(want) - {e['name'] for e in entries}
if missing:
    sys.exit(f'not found in {mdir}: {sorted(missing)}')
with open('.lake/package-overrides.json', 'w') as f:
    json.dump({'version': ours['version'], 'packages': entries}, f, indent=1)
    f.write('\n')
print(f'wrote .lake/package-overrides.json ({len(entries)} packages from {mdir})')
EOF
