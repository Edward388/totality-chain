# totality-chain

This repository contains every proof in the paper at [yoonsulee.org](https://yoonsulee.org), as Lean files (except the modules listed at the end). You can read any proof here on GitHub, and you can download the repository and have your own computer check every proof: `lake build` checks that each proof is correct, and the `#print axioms` lines at the end of each file show what each theorem depends on.

New proofs are added continuously. This repository is updated every time the paper is updated, and each version is tagged with its date, so you can always check the latest proofs or go back to any earlier version.

## Check it yourself

Install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
git clone https://github.com/Edward388/totality-chain
cd totality-chain
scripts/get_cache.sh totality5   # optional: prebuilt files of this version (any folder; no argument = all)
cd totality5                     # or any folder of the table below
lake build
```

`scripts/get_cache.sh` downloads the prebuilt `.lake/build` of each named folder from the GitHub release of this version's tag (file `VERSION`; the release asset `cache.txt` lists the parts, their SHA-256 and the source commit each folder's cache was built from), checks every part and unpacks it; `lake build` then finds everything built. A cache is used only when it was built from the same source commit as the folder's code in this version (the `rev` lines of `VERSION`, the Source commit column below); otherwise `get_cache.sh` says so and the folder is built with `lake build`. A new version's cache is built on Kamiak after each update; until it is uploaded, `get_cache.sh` says that the folder's cache is still being prepared. Build times on Kamiak (Washington State University's cluster):

| Folder | From scratch | With the cache |
|---|---|---|
| `totality/` | about 9 h (4 threads, 192 GB) | none for this tag (next tag) |
| `totality2/` | about 4.5 h (2–4 threads, 192 GB) | none for this tag (see below) |
| `totality3/` | about 7 h (2 threads, 360 GB) | none for this tag (see below) |
| `totality4/` | more than 11 h (2 threads, 360 GB) | none for this tag (see below) |
| `totality5/` | about 46 min (4 threads, 192 GB) | 4 s (nothing rebuilt; tested from a fresh clone, 2026-12-13) |

**In this tag (`v2026.12.12`) the code of `totality2/`, `totality3/` and `totality4/` does not build** (`totality2`: `ns.LocalCont` misses an import, `lib.VandPrep`, lakefile roots; `totality3`: `lib.GeomCauchy`; `totality4`: `lib.PowList`). These were fixed after the tag; use these three folders from the next tag on, which also gets their caches. `totality/` builds in this tag. **The cache of this tag is for `totality5/` only; the other folders get their caches from the next tag.**

Building from scratch needs a lot of memory for a few large certificate files (the amounts in parentheses above); with fewer threads (`LEAN_NUM_THREADS`) less memory is needed. To check one file and see its axioms: `lake env lean work/found/Pnp1045.lean` (in that folder).

No file imports Mathlib; each folder needs Lean 4 core only. A principle such as excluded middle or choice is taken as a hypothesis of the theorem that needs it, not as an axiom.

## Folders

Each folder is a Lake project of its own (its own `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`), so the folders build independently.

| Folder | What it covers | Lean files | Source commit |
|---|---|---|---|
| `totality/` | Langlands reciprocity: Gauss sums, quadratic, cubic and quartic reciprocity, Hecke characters | 3207 | `7a4fa333` |
| `totality2/` | Navier–Stokes, Birch and Swinnerton-Dyer, Hodge | 9803 | `3a394162` |
| `totality3/` | Yang–Mills | 1700 | `93366bd1` |
| `totality4/` | the shared library (natural numbers, integers, rings) used by the other folders | 3730 | `0d89c47c` |
| `totality5/` | foundations of mathematics, P vs NP, motives | 2768 | `9b49c69e` |

This version, tag `v2026.12.12`, is the same as the Lean appendix of the paper ([Section 94](https://yoonsulee.org/ref/sec-lean-all.html)): its source commits are the ones in the table. `scripts/check_axioms.sh <folder> <file> ...` compiles files and fails if a `#print axioms` line reports an axiom; the CI workflow runs it on the files changed by each push.

## Not yet included

* Working folders: `work/open/`, `work/open_annex_draft/`, `work/retired/`, `work/imported/user/`, and test files (`*_test.lean`, `Test.lean`).
* Modules that import generated modules (the generated files are produced by scripts that are being turned into in-repository generators); they will be added after the generators are cleaned up.

  In `totality3/` (56 modules):

  - `ym.BTail2` (needs `ym.FJ2`)
  - `ym.BTail4` (needs `ym.FJ5`)
  - `ym.Cover04T` (needs `ym.TMCoverPA`)
  - `ym.Cover04T8` (needs `ym.TMCoverPA8`)
  - `ym.Cover04T8B` (needs `ym.TMCoverPA8B`)
  - `ym.Cover04TB` (needs `ym.TMCoverPAB`)
  - `ym.Cover08` (needs `ym.TMCoverHi`)
  - `ym.Cover08T` (needs `ym.TMCoverPA`)
  - `ym.Cover08T8` (needs `ym.TMCoverPA8`)
  - `ym.Cover08T8B` (needs `ym.TMCoverPA8B`)
  - `ym.Cover08TB` (needs `ym.TMCoverPAB`)
  - `ym.Cover16T` (needs `ym.Cover08T`)
  - `ym.Cover16T8` (needs `ym.Cover08T8`)
  - `ym.Cover16T8B` (needs `ym.Cover08T8B`)
  - `ym.Cover32T8` (needs `ym.Cover16T8`)
  - `ym.Cover64T8` (needs `ym.Cover32T8`)
  - `ym.FJ0` (needs `ym.J0Link`)
  - `ym.FJ1` (needs `ym.FJ0`)
  - `ym.FJ2` (needs `ym.FJ0`)
  - `ym.FJ3` (needs `ym.FJ2`)
  - `ym.FJ4` (needs `ym.FJ2`)
  - `ym.FJ5` (needs `ym.FJ4`)
  - `ym.GapBothBoxFlow04` (needs `ym.Cover04T8`)
  - `ym.GapBothBoxFlow04B` (needs `ym.Cover04T8B`)
  - `ym.GapBothBoxFlow08` (needs `ym.Cover08T8`)
  - `ym.GapBothBoxFlow08B` (needs `ym.Cover08T8B`)
  - `ym.GapBothBoxFlow08J` (needs `ym.Cover08T8B`)
  - `ym.GapBothBoxFlow08JR` (needs `ym.GapBothBoxFlow08J`)
  - `ym.GapBothBoxFlow16` (needs `ym.Cover16T8`)
  - `ym.GapBothBoxFlow16B` (needs `ym.Cover16T8B`)
  - `ym.GapBothBoxFlow16J` (needs `ym.Cover16T8B`)
  - `ym.GapBothBoxFlow16JR` (needs `ym.GapBothBoxFlow16J`)
  - `ym.GapBothBoxFlow32JR` (needs `ym.Cover32T8`)
  - `ym.GapBothBoxFlow64JR` (needs `ym.Cover64T8`)
  - `ym.GapBothFlow04` (needs `ym.Cover04T8`)
  - `ym.GapBothFlow08` (needs `ym.GapBothFlow04`)
  - `ym.GapBothFlow16` (needs `ym.GapBothFlow04`)
  - `ym.GapBoxFlow04` (needs `ym.Cover04T8`)
  - `ym.GapCauchyFlow04` (needs `ym.Cover04T8`)
  - `ym.GapCauchyFlow08` (needs `ym.Cover08T8`)
  - `ym.GapFlow04T` (needs `ym.Cover04T`)
  - `ym.GapFlow08T` (needs `ym.Cover08T`)
  - `ym.GapFlow16` (needs `ym.LadderMain16`)
  - `ym.GapFlow24` (needs `ym.LadderMain24`)
  - `ym.GapFlow32` (needs `ym.LadderMain32`)
  - `ym.GapFlow8` (needs `ym.LadderMain`)
  - `ym.J0All` (needs `ym.J0Small`)
  - `ym.J0Link` (needs `ym.J0All`)
  - `ym.TMCoverHi` (needs `ym.TMC0`)
  - `ym.TMCoverPA8B` (needs `ym.TMCoverPA8`)
  - `ym.TMCoverPAB` (needs `ym.TMCoverPA`)
  - `ym.TMCoverPB8B` (needs `ym.TMCoverPB8`)
  - `ym.TMCoverPBB` (needs `ym.TMCoverPB`)
  - `ym.TMCoverPC8B` (needs `ym.TMCoverPC8`)
  - `ym.VL2Low` (needs `ym.VL2C0_0`)
  - `ym.VUDecS` (needs `ym.VRcP0u`)

## License

Copyright 2026 Yoonsu Lee. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
