#!/bin/bash
# Replay the complete conditional theorem, with all literature inputs
# as ordinary hypotheses. Run this in the pinned Lean environment.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lake build Seese
export PATH="$(lean --print-prefix)/bin:$PATH"
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
lake env leanexport Seese -- Seese.paper_results > "$tmpdir/proof.ndjson"
cd "$tmpdir"
python3 - <<'PY'
from pathlib import Path
import json
Path('proof.json').write_text(json.dumps(dict(use_stdin=False,
    export_file_path=str(Path('proof.ndjson').resolve()),
    permitted_axioms=['propext','Quot.sound','Classical.choice'],
    unpermitted_axiom_hard_error=True,num_threads=2,
    nat_extension=True,string_extension=True)))
PY
for checker in leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
    case "$checker" in
      leanchecker-paranoid) set -- --silent --from-export proof.ndjson;;
      lean4lean) set -- --import proof.ndjson;;
      nanoda_bin) set -- proof.json;;
      *) set -- proof.ndjson;;
    esac
    echo "Checking Seese.paper_results with $checker"
    "$checker" "$@"
done
