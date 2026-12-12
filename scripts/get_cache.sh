#!/bin/sh
# Fetch the prebuilt build directory (.lake/build: .olean, .ilean and Lake trace files) of each folder for this
# version from the GitHub release named in CACHE.txt, check its SHA-256 and unpack it into the folder.
# usage: scripts/get_cache.sh [folder ...]   (default: all five folders)
# Afterwards `lake build` in a folder rebuilds only the modules whose source differs from the cached build.
set -e
cd "$(dirname "$0")/.."
[ -f CACHE.txt ] || { echo "no CACHE.txt: no cache for this version, lake build will build from scratch"; exit 0; }
tag=$(awk '$1=="tag" {print $2}' CACHE.txt)
base="https://github.com/Edward388/totality-chain/releases/download/$tag"
folders="$*"; [ -n "$folders" ] || folders="totality totality2 totality3 totality4 totality5"
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
for f in $folders; do
  parts=$(awk -v f="$f" '$1=="part" && $2==f {print $3}' CACHE.txt)
  if [ -z "$parts" ]; then echo "$f: no cache in CACHE.txt"; continue; fi
  tmp=$(mktemp -d)
  for p in $parts; do
    echo "$f: $p"
    curl -fsSL --retry 3 -o "$tmp/$p" "$base/$p"
    want=$(awk -v p="$p" '$1=="part" && $3==p {print $4}' CACHE.txt)
    [ "$(sha "$tmp/$p")" = "$want" ] || { echo "$f: SHA-256 of $p does not match CACHE.txt"; rm -rf "$tmp"; exit 1; }
  done
  (cd "$tmp" && cat $parts) | tar -xJf - -C "$f"
  rm -rf "$tmp"
  echo "$f: cache unpacked into $f/.lake/build"
done
