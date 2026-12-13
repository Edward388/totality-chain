#!/bin/sh
# Fetch the prebuilt build directory (.lake/build: .olean, .ilean and Lake trace files) of each folder for this
# version from the GitHub release of the tag in VERSION (asset cache.txt lists the parts, their SHA-256 and the
# source commit each folder's cache was built from), check every part and unpack it into the folder.
# A cache is used only when it was built from the same source commit as the folder's code in this version
# (the "rev" lines of VERSION, or the Source commit column of README.md); otherwise the folder is built with lake build.
# A line "nobuild F reason" in cache.txt means the code of F in this tag does not build: get_cache.sh prints the reason.
# usage: scripts/get_cache.sh [folder ...]   (default: every folder of the repository)
set -e
cd "$(dirname "$0")/.."
tag=$(head -1 VERSION 2>/dev/null || true)
[ -n "$tag" ] || { echo "no VERSION file: no cache for this checkout; lake build builds every folder from scratch"; exit 0; }
base="https://github.com/Edward388/totality-chain/releases/download/$tag"
folders="$*"
[ -n "$folders" ] || folders=$(for d in */; do [ -f "$d/lakefile.toml" ] && printf '%s ' "${d%/}"; done)
coderev() {  # source commit of folder $1 in this version
  r=$(awk -v f="$1" '$1=="rev" && $2==f {print $3}' VERSION)
  [ -n "$r" ] || r=$(grep "^| \`$1/\` |" README.md 2>/dev/null | awk -F'`' '{print $(NF-1)}')
  echo "$r"
}
same() { case "$1" in "") return 1;; esac; case "$2" in "") return 1;; esac
         case "$1" in "$2"*) return 0;; esac; case "$2" in "$1"*) return 0;; esac; return 1; }
man=$(mktemp)
if ! curl -fsSL --retry 3 -o "$man" "$base/cache.txt"; then
  rm -f "$man"
  for f in $folders; do echo "$f: the cache of $tag is still being prepared; lake build in $f builds it from scratch"; done
  exit 0
fi
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
for f in $folders; do
  nb=$(awk -v f="$f" '$1=="nobuild" && $2==f {$1=""; $2=""; sub(/^  /, ""); print}' "$man")
  if [ -n "$nb" ]; then echo "$f: $tag: $nb"; echo "$f: no cache for this tag; check $f with the next tag"; continue; fi
  parts=$(awk -v f="$f" '$1=="part" && $2==f {print $3}' "$man")
  if [ -z "$parts" ]; then echo "$f: the cache of $tag is still being prepared; lake build in $f builds it from scratch"; continue; fi
  src=$(awk -v f="$f" '$1=="src" && $2==f {print $3}' "$man"); code=$(coderev "$f")
  if ! same "$src" "$code"; then
    echo "$f: the cache in this release was built from commit $src, not from this version's code ($code);"
    echo "$f: the cache matches the code from the next tag on; for now build $f with lake build"
    continue
  fi
  tmp=$(mktemp -d)
  for p in $parts; do
    echo "$f: $p"
    curl -fsSL --retry 3 -o "$tmp/$p" "$base/$p"
    want=$(awk -v p="$p" '$1=="part" && $3==p {print $4}' "$man")
    [ "$(sha "$tmp/$p")" = "$want" ] || { echo "$f: SHA-256 of $p does not match cache.txt"; rm -rf "$tmp" "$man"; exit 1; }
  done
  (cd "$tmp" && cat $parts) | tar -xJf - -C "$f"
  rm -rf "$tmp"
  echo "$f: cache (built from $src, the code of this version) unpacked into $f/.lake/build; lake build has nothing to rebuild"
done
rm -f "$man"
