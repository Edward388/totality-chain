/-
  lib/acc/AccFieldCost50.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F50: the monomials of the
  summed polynomial sumP (polsS Gl Bd w ss) of the SYM table (AccSumSym) have at most dF Gl Bd 1 N variables, where dF is
  the degree component of the layer recursion (= (DNfun2 (layT Gl σ) Bd 1 N).1 for every σ, dF_eq), N = lenS ss:
      MonLe (dF Gl Bd 1 (lenS ss)) (sumP (polsS Gl Bd w ss))                                      (mon_polsS)
  With rows_symL (AccFieldCost49) this is the row hypothesis of cellsP_bits (AccFieldCost48).
    dF_eq, mon_of_deg, mon_app, mon_sum_fold, mon_polsS
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost49

namespace LibAccFieldCost50
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI
  LibAccFoldStep LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccSumFold LibAccTopMaj
  LibAccTopOne LibAccGateDeg LibAccSumMaj LibAccSymSeed LibAccMajSum LibAccPolAnd LibAccTopSum
  LibAccFieldCost37 LibAccFieldCost48 LibAccFieldCost49 LibAccGoodMajor LibAccMajSum LibAccSumSym

/-- the degree component of the layer recursion. -/
def dF : GL → List (Nat × Nat) → Nat → Nat → Nat
  | [], _, D, _ => D
  | (_, _, _, _) :: Gl, Bd, D, N => dF Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

theorem dF_eq : ∀ (Gl : GL) (σ : List (List (List Nat))) (Bd : List (Nat × Nat)) (D N : Nat),
    dF Gl Bd D N = (DNfun2 (layT Gl σ) Bd D N).1
  | [], _, _, _, _ => rfl
  | (_, _, _, _) :: Gl, σ, Bd, _, _ => dF_eq Gl (tlS σ) (tlB Bd) _ _

theorem mon_of_deg (D : Nat) : ∀ (r : PolI), degLe D r → MonLe D r
  | [], _ => trivial
  | (_, _) :: r, ⟨h1, h2⟩ => ⟨h1, mon_of_deg D r h2⟩

theorem mon_app (D : Nat) : ∀ (P Q : PolI), MonLe D P → MonLe D Q → MonLe D (P ++ Q)
  | [], _, _, hQ => hQ
  | (_, _) :: P, Q, ⟨h1, h2⟩, hQ => ⟨h1, mon_app D P Q h2 hQ⟩

theorem mon_sum_fold (Gl : GL) (Bd : List (Nat × Nat)) (w N : Nat) (hn : norm (varI w) ≤ N) :
    ∀ ss : List (List (List (List Nat))), AllP (fun σ => BdOK (layT Gl σ) Bd) ss →
      MonLe (dF Gl Bd 1 N) (sumP (mapL (fun σ => (foldB2 (layT Gl σ) Bd 1 N (varI w)).1) ss))
  | [], _ => trivial
  | σ :: ss, ⟨hB, hT⟩ => by
    have h := (foldB2_bound (layT Gl σ) Bd 1 N (varI w) hB ⟨Nat.le_refl 1, trivial⟩ hn).1
    rw [← dF_eq Gl σ Bd 1 N] at h
    exact mon_app _ _ _ (mon_of_deg _ _ h) (mon_sum_fold Gl Bd w N hn ss hT)

/-- **The monomials of the SYM polynomial have bounded degree.** -/
theorem mon_polsS (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List (List (List (List Nat))))
    (hB : AllP (fun σ => BdOK (layT Gl σ) Bd) ss) (hn : norm (varI w) ≤ lenS ss) :
    MonLe (dF Gl Bd 1 (lenS ss)) (sumP (polsS Gl Bd w ss)) :=
  mon_sum_fold Gl Bd w (lenS ss) hn ss hB

end LibAccFieldCost50

#print axioms LibAccFieldCost50.dF_eq
#print axioms LibAccFieldCost50.mon_of_deg
#print axioms LibAccFieldCost50.mon_app
#print axioms LibAccFieldCost50.mon_sum_fold
#print axioms LibAccFieldCost50.mon_polsS
