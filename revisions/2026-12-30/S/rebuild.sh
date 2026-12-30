#!/bin/bash
set -euo pipefail
umask 077
[[ $# == 3 ]] || { echo "Usage: bash rebuild.sh NEW_OUTPUT PACKAGES TOOLCHAIN_BIN" >&2; exit 2; }
[[ ! -e "$1" && ! -L "$1" ]] || { echo "Output already exists" >&2; exit 2; }
src=$(cd -- "$(dirname -- "$0")" && pwd -P)
out=$(realpath -m -- "$1")
pkg=$(realpath -e -- "$2")
bin=$(realpath -e -- "$3")
[[ "$out/" != "$src/"* && "$out/" != "$pkg/"* && "$out/" != "$(dirname "$bin")/"* ]]
[[ "$out$pkg$bin" != *:* && -x "$bin/lean" && -x "$bin/leanchecker" && -x "$bin/lake" ]]
cd "$src"
mkdir -- "$out"
mkdir -- "$out"/{tmp,home,cache}
env -i HOME="$out/home" LANG=C.UTF-8 PATH="$bin:/usr/bin:/bin" TMPDIR="$out/tmp" \
    LAKE_CACHE_DIR="$out/cache" GIT_OPTIONAL_LOCKS=0 GIT_NO_LAZY_FETCH=1 GIT_ALLOW_PROTOCOL=file \
    LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
    /usr/bin/python3 -IBu verify.py "$out" "$pkg" >"$out/tmp/build.log" 2>&1
cat "$out/run.json"
