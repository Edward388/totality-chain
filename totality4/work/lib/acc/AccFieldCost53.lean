/-
  lib/acc/AccFieldCost53.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F53: the pruning cells of
  the actual LF table, the third part of sat_save_LC (AccFieldCost46). LFC (…).1 is LF = symS over the product list PF
  (AccSymClosedMD, LFC_val), so cells_symS (AccFieldCost52) gives
      cellsP (LFC n R ps fac f kd B Lm Fs).1 ≤ (Kq + 1)·(lenS PF · nF G Bd 1 (lenS PF))·(dF G Bd 1 (lenS PF) + 1)
  with G = glOf … (Lm + 1), Bd = bdOf (maxEF fac f) G.
    cells_LFC
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost52

namespace LibAccFieldCost53
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI
  LibAccFoldStep LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccSumFold LibAccTopMaj
  LibAccTopOne LibAccGateDeg LibAccSumMaj LibAccSymSeed LibAccMajSum LibAccPolAnd LibAccTopSum
  LibAccFieldCost37 LibAccFieldCost48 LibAccFieldCost49 LibAccFieldCost50 LibAccFieldCost51 LibAccFieldCost52 LibAccGoodMajor
  LibAccMajSum LibAccSumSym LibAccSatCostB23 LibAccPolAnd LibAccSymSeed LibAccSatCostB19 LibAccSymClosedMD LibAccToLCGL
  LibAccTimedSlots LibAccToLC LibAccPrimeList LibAccMajFinal
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable

/-- **The pruning cells of the actual LF table.** -/
theorem cells_LFC (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat)))
    (hB : AllP (fun σ => BdOK (layT (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) σ) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))) (PF n R ps fac f kd B Lm Fs))
    (hn : norm (varI (compF R ps fac f n).2.1) ≤ lenS (PF n R ps fac f kd B Lm Fs)) :
    cellsP (LFC n R ps fac f kd B Lm Fs).1 ≤
      ((lastD (sqNat (kAt R ps kd (Lm + 1) + 1) (depth2 (lenS (PF n R ps fac f kd B Lm Fs)))) (msOf (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) Lm) (tlB (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))) (1 * (3 ^ depth2 (lenS (PF n R ps fac f kd B Lm Fs)) * (hdB (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))).1))
      (lenS (PF n R ps fac f kd B Lm Fs) * aN (depth2 (lenS (PF n R ps fac f kd B Lm Fs))) (hdB (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))).2 ^ 1)) - 1) + 1) * (lenS (PF n R ps fac f kd B Lm Fs) * nF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (lenS (PF n R ps fac f kd B Lm Fs))) *
        (dF (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1 (lenS (PF n R ps fac f kd B Lm Fs)) + 1) := by
  rw [LFC_val]
  exact cells_symS _ _ _ _ _ _ _ _ hB hn

end LibAccFieldCost53

#print axioms LibAccFieldCost53.cells_LFC
