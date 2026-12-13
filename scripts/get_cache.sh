#!/bin/sh
# Fetch the prebuilt build directory (.lake/build: .olean, .ilean and Lake trace files) of each folder for this
# version from the GitHub release of the tag in VERSION (asset cache.txt lists the parts and their SHA-256),
# check every part and unpack it into the folder.
# usage: scripts/get_cache.sh [folder ...]   (default: every folder of the repository)
# Afterwards `lake build` in a folder rebuilds only the modules whose source differs from the cached build.
set -e
cd "$(dirname "$0")/.."
tag=$(cat VERSION 2>/dev/null || true)
[ -n "$tag" ] || { echo "no VERSION file: no cache for this checkout; lake build builds every folder from scratch"; exit 0; }
base="https://github.com/Edward388/totality-chain/releases/download/$tag"
folders="$*"
[ -n "$folders" ] || folders=$(for d in */; do [ -f "$d/lakefile.toml" ] && printf '%s ' "${d%/}"; done)
man=$(mktemp)
if ! curl -fsSL --retry 3 -o "$man" "$base/cache.txt"; then
  rm -f "$man"
  for f in $folders; do echo "$f: the cache of $tag is still being prepared; lake build in $f builds it from scratch"; done
  exit 0
fi
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
for f in $folders; do
  parts=$(awk -v f="$f" '$1=="part" && $2==f {print $3}' "$man")
  if [ -z "$parts" ]; then echo "$f: the cache of $tag is still being prepared; lake build in $f builds it from scratch"; continue; fi
  src=$(awk -v f="$f" '$1=="src" && $2==f {print $3}' "$man")
  tmp=$(mktemp -d)
  for p in $parts; do
    echo "$f: $p"
    curl -fsSL --retry 3 -o "$tmp/$p" "$base/$p"
    want=$(awk -v p="$p" '$1=="part" && $3==p {print $4}' "$man")
    [ "$(sha "$tmp/$p")" = "$want" ] || { echo "$f: SHA-256 of $p does not match cache.txt"; rm -rf "$tmp" "$man"; exit 1; }
  done
  (cd "$tmp" && cat $parts) | tar -xJf - -C "$f"
  rm -rf "$tmp"
  if [ "$src" = "$tag" ]; then echo "$f: cache unpacked into $f/.lake/build (built from $tag itself: lake build has nothing to rebuild)"
  else echo "$f: cache unpacked into $f/.lake/build (built from source $src: lake build rebuilds the modules changed since)"; fi
done
rm -f "$man"
