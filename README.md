# totality-chain

Paper: [The Totality Theorem](https://yoonsulee.org) · Open problems and contributions: [totality-open](https://github.com/Edward388/totality-open)

This repository's commit set is the same version as section 94 (the Lean code appendix) of the paper: tag `v2026.12.11`.

Every listing in the paper is a committed file of this repository. Each folder below is one working copy of the chain, a Lake project of its own with its own `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`, so the folders build independently.

| Folder | Lean files | Source commit |
|---|---|---|
| `totality/` | 3174 | `114b1fd4` |
| `totality2/` | 9695 | `e8a7d661` |
| `totality3/` | 1640 | `eecd9b9e` |
| `totality4/` | 3643 | `94e5e157` |
| `totality5/` | 2650 | `0718397f` |

## Checking a folder

```sh
git clone https://github.com/Edward388/totality-chain
cd totality-chain/totality5      # or any other folder
lake exe cache get              # fetch the Mathlib cache
lake build                      # check every module listed in lakefile.toml
lake env lean work/found/Pnp1045.lean   # any file: its #print axioms lines are at the end
```

Each theorem file ends with `#print axioms` lines, which show the axioms each theorem uses. A principle such as excluded middle or choice is taken as a hypothesis of the theorem that needs it, not as an axiom.

## Not in this first version

* Working folders: `work/open/`, `work/open_annex_draft/`, `work/retired/`, `work/imported/user/`, and test files (`*_test.lean`, `Test.lean`).
* Modules that import generated modules (the generated files are produced by scripts that are being turned into in-repository generators); they will be added after the generators are cleaned up. In `totality3/` (56 modules):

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

Apache License 2.0, see [LICENSE](LICENSE).
