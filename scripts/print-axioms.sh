#!/usr/bin/env bash
set -euo pipefail

# Print the axioms of every listed theorem. `verification/axioms.txt` is an ordinary
# (non-module) Lean file kept under a .txt name, because Palomar requires every
# `.lean` file to use the module header, and `#print axioms` on imported
# declarations is not available from a module file. We copy it to a temporary
# `.lean` file and run it against the built library.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/ramseygoldbach-axioms.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
cp verification/axioms.txt "$scratch/Axioms.lean"
lake env lean "$scratch/Axioms.lean" | tee "${1:-/dev/stdout}" >/dev/null
