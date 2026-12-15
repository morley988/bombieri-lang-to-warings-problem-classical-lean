#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
build="$root/.waring-build"
mkdir -p "$build"
cd "$build"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
ulimit -s unlimited || true

if [[ -n "${PROJECT04:-}" ]]; then
  project="$(cd "$PROJECT04" && pwd -P)"
else
  project="$build/Arithmetic/project-04"
fi

if [[ -z "${PROJECT04:-}" ]]; then
  url=https://math.mit.edu/~drew/alpoge-anon-claude/source
  for part in 5 6; do
    f="Arithmetic_part${part}of14.tar.gz"
    if [[ "$part" = 5 ]]; then
      sha=4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a
    else
      sha=a815d8d127bf509d214a280e3ea23ef8b2837ab097872fd6442f25d440bde2cb
    fi
    if [[ ! -f "$f" ]]; then
      curl --fail --location --retry 3 -o "$f.tmp" "$url/$f"
      mv "$f.tmp" "$f"
    fi
    echo "$sha  $f" | sha256sum -c -
    tar -xzf "$f" --wildcards 'Arithmetic/project-04/*'
  done
fi
cd "$project"
sha256sum -c - <<'SUM'
012e92e73d3e873298f4305af80a7bc5dc625330d974bb9219aaf308b637a0a7  src/Statements/UniformBombieriLang.lean
ce33e73ed96e2fc5c1176e9d197be6f3b285712e430c3ad06102831e52e91151  src/Statements/UniformBombieriLangProved.lean
SUM
grep -F 'd13f23b723b8a846827a245b89c10fc7d3f11612' lake-manifest.json
lean --version | grep '4.34.1'
if [[ ! -f .lake/build/lib/lean/Statements/UniformBombieriLangProved.olean ]]; then
  lake exe cache get
fi
lake build Statements.UniformBombieriLangProved 2>&1 | tee "$build/upstream.log"
paths="$(lake env printenv LEAN_PATH | python3 -c 'import os,sys;print(":".join(os.path.abspath(x) for x in sys.stdin.read().strip().split(":") if x))')"
export LEAN_PATH="$build/lib:$paths"
cd "$root/src"
lean --version | grep -F '4.34.1'

compile_one() {
  local source="$1"
  local output="$build/lib/${source%.lean}.olean"
  mkdir -p "$(dirname "$output")"
  echo "Building $source"
  case "$source" in
    OAI/*) lean -j1 -DautoImplicit=false -o "$output" "$source" ;;
    *) lean -j2 -o "$output" "$source" ;;
  esac
}

audit_one() {
  local module="$1"
  lean -j1 "Audit$module.lean" 2>&1 | tee "$build/$module.log"
  cp "$root/$module.names" "$build/"
  (cd "$build" && python3 "$root/check.py" "$module")
}

while IFS= read -r source; do
  compile_one "$source" </dev/null
done < "$root/order"
compile_one CoreCheck.lean
audit_one CoreCheck
compile_one Positive.lean
compile_one Waring.lean
audit_one Waring

if [[ "${FRESH:-0}" = 1 ]]; then
  leanchecker --fresh Waring 2>&1 | tee "$build/fresh.log"
fi
