/-
  lib/acc/AccFieldCost52.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F52: the pruning cells of
  the SYM table symS (AccSumSym) itself, with the stored top count Kq = lastD … − 1:
      cellsP (symS gs k n t Gl Bd w ss) ≤ (Kq + 1)·(lenS ss · nF G Bd 1 (lenS ss))·(dF G Bd 1 (lenS ss) + 1),
  G = (gs, k, n, t) :: Gl, from cells_symL, norm_polsS (AccFieldCost51) and mon_polsS (AccFieldCost50).
    cells_symS
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost51

namespace LibAccFieldCost52
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI
  LibAccFoldStep LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccSumFold LibAccTopMaj
  LibAccTopOne LibAccGateDeg LibAccSumMaj LibAccSymSeed LibAccMajSum LibAccPolAnd LibAccTopSum
  LibAccFieldCost37 LibAccFieldCost48 LibAccFieldCost49 LibAccFieldCost50 LibAccFieldCost51 LibAccGoodMajor LibAccMajSum
  LibAccSumSym LibAccSatCostB23 LibAccPolAnd LibAccSymSeed

/-- **The pruning cells of the SYM table.** -/
theorem cells_symS (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat)
    (ss : List (List (List (List Nat))))
    (hB : AllP (fun σ => BdOK (layT ((gs, k, n, t) :: Gl) σ) Bd) ss) (hn : norm (varI w) ≤ lenS ss) :
    cellsP (symS gs k n t Gl Bd w ss) ≤
      ((lastD (sqNat (k + 1) (depth2 (lenS ss))) (msOf Gl (tlB Bd) (1 * (3 ^ depth2 (lenS ss) * (hdB Bd).1))
      (lenS ss * aN (depth2 (lenS ss)) (hdB Bd).2 ^ 1)) - 1) + 1) * (lenS ss * nF ((gs, k, n, t) :: Gl) Bd 1 (lenS ss)) *
        (dF ((gs, k, n, t) :: Gl) Bd 1 (lenS ss) + 1) :=
  Nat.le_trans (cells_symL _ _ _ (mon_polsS _ Bd w ss hB hn))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (norm_polsS _ Bd w ss hB hn)))

end LibAccFieldCost52

#print axioms LibAccFieldCost52.cells_symS
