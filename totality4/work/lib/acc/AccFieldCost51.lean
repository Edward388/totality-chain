/-
  lib/acc/AccFieldCost51.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F51: the pruning cells of
  the SYM table. For symL P K with monomials of at most r variables (AccFieldCost49),
      cellsP (symL P K) ≤ (K + 1)·norm P·(r + 1)                                                  (cells_symL)
  and the summed polynomial of the table has norm at most lenS ss · nF (each folded copy has norm ≤ nF, AccFold2,
  AccFieldCost38):
      norm (sumP (polsS Gl Bd w ss)) ≤ lenS ss · nF Gl Bd 1 (lenS ss)                             (norm_polsS)
  With mon_polsS (AccFieldCost50) these bound the third part of sat_save_LC (AccFieldCost46).
    cells_symL, normle_fold, lenP_map, norm_polsS
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost50

namespace LibAccFieldCost51
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI
  LibAccFoldStep LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccSumFold LibAccTopMaj
  LibAccTopOne LibAccGateDeg LibAccSumMaj LibAccSymSeed LibAccMajSum LibAccPolAnd LibAccTopSum
  LibAccFieldCost37 LibAccFieldCost38 LibAccFieldCost48 LibAccFieldCost49 LibAccFieldCost50 LibAccGoodMajor LibAccMajSum
  LibAccSumSym LibAccSatCostB23 LibAccSatCostB17 LibAccPolAnd LibAccSymSeed

theorem cells_symL (r : Nat) (P : List (Int × List Nat)) (K : Nat) (h : MonLe r P) :
    cellsP (symL P K) ≤ (K + 1) * norm P * (r + 1) := by
  have h1 := cellsP_le r (symL P K) (rows_symL r P K h)
  rw [← LibAccSatTotal.lenL_eq] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (lenSym_le P K))

theorem normle_fold (Gl : GL) (Bd : List (Nat × Nat)) (w N : Nat) (hn : norm (varI w) ≤ N) :
    ∀ ss : List (List (List (List Nat))), AllP (fun σ => BdOK (layT Gl σ) Bd) ss →
      NormLe (nF Gl Bd 1 N) (mapL (fun σ => (foldB2 (layT Gl σ) Bd 1 N (varI w)).1) ss)
  | [], _ => trivial
  | σ :: ss, ⟨hB, hT⟩ => by
    have h := (foldB2_bound (layT Gl σ) Bd 1 N (varI w) hB ⟨Nat.le_refl 1, trivial⟩ hn).2
    rw [← nF_eq Gl σ Bd 1 N] at h
    exact ⟨h, normle_fold Gl Bd w N hn ss hT⟩

theorem lenP_map {α : Type} (g : α → PolI) : ∀ l : List α, lenP (mapL g l) = LibAccTopOne.lenS l
  | [] => rfl
  | _ :: l => congrArg (· + 1) (lenP_map g l)

/-- **The norm of the summed SYM polynomial.** -/
theorem norm_polsS (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List (List (List (List Nat))))
    (hB : AllP (fun σ => BdOK (layT Gl σ) Bd) ss) (hn : norm (varI w) ≤ lenS ss) :
    norm (sumP (polsS Gl Bd w ss)) ≤ lenS ss * nF Gl Bd 1 (lenS ss) := by
  have h := norm_sumP_le _ _ (normle_fold Gl Bd w (lenS ss) hn ss hB)
  unfold polsS
  rw [lenP_map] at h
  exact h

end LibAccFieldCost51

#print axioms LibAccFieldCost51.cells_symL
#print axioms LibAccFieldCost51.normle_fold
#print axioms LibAccFieldCost51.lenP_map
#print axioms LibAccFieldCost51.norm_polsS
