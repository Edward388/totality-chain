/-
  lib/WeilInvT.lean — T46 shared library: transposes of invertible list matrices (lang/WeilLin), Poincaré pairing symmetry.
    dims_tr                 Dims n n A ⇒ Dims n n (tr n A)
    idM_symm                LibDet.idM i k = LibDet.idM k i
    tr_mm_id                A' A = I ⇒ (tr A)(tr A') = I
    isInv_tr                IsInv n A ⇒ IsInv n (tr n A)
    perfect_tr              Perfect b b' P ⇒ Perfect b' b (tr b P)   (a perfect pairing stays perfect after swapping the factors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WeilInv

namespace LibWeilInvT
open DetChain LibSemi LibSum LibLegSum LibMat LibWeilBridge LibDet LibAdj LibWeilInv

variable {S : Type} (K : CRing S)

theorem dims_tr (n : Nat) (A : List (List S)) (hA : WeilLin.Dims n n A) : WeilLin.Dims n n (WeilLin.tr K n A) := by
  refine ⟨len_tr K n A, ?_⟩
  intro row hrow
  have : ∃ j, j ∈ List.range n ∧ WeilLin.col K j A = row := mem_map_ex _ _ row hrow
  obtain ⟨j, _, e⟩ := this
  rw [← e, len_col]; exact hA.1

theorem idM_symm (i k : Nat) : LibDet.idM K i k = LibDet.idM K k i := by
  show indK (toSemi K) (decide (i = k)) = indK (toSemi K) (decide (k = i))
  cases h : decide (i = k) with
  | true =>
    have e : i = k := of_decide_eq_true h
    subst e; rw [h]
  | false =>
    cases h' : decide (k = i) with
    | false => rfl
    | true => exact absurd (of_decide_eq_true h').symm (of_decide_eq_false h)

theorem toF_tr (n : Nat) (A : List (List S)) (hA : WeilLin.Dims n n A) (i j : Nat) (hi : i < n) (hj : j < n) :
    toF K (WeilLin.tr K n A) i j = LibMat.trans (toF K A) i j :=
  tr_eq K n A i j hi (by rw [hA.1]; exact hj)

/-- A' A = I ⇒ (tr A)(tr A') = I. -/
theorem tr_mm_id (n : Nat) (A A' : List (List S)) (hA : WeilLin.Dims n n A) (hA' : WeilLin.Dims n n A')
    (h : WeilLin.mm K n A' A = WeilLin.idM K n) :
    WeilLin.mm K n (WeilLin.tr K n A) (WeilLin.tr K n A') = WeilLin.idM K n := by
  have dT := dims_tr K n A hA
  have dT' := dims_tr K n A' hA'
  apply mat_ext K n n _ _ (dims_mm K n n n _ _ dT) (dims_idM K n)
  intro i k hi hk
  rw [toF_mm K n _ _ dT dT' i k hi hk, toF_idM K n i k hi hk]
  refine (mmul_congr_l K n _ (LibMat.trans (toF K A)) _ i k (fun j hj => toF_tr K n A hA i j hi hj)).trans ?_
  refine (mmul_congr_r K n _ _ (LibMat.trans (toF K A')) i k (fun j hj => toF_tr K n A' hA' j k hj hk)).trans ?_
  refine (trans_mmul (toSemi K) n (toF K A') (toF K A) i k).symm.trans ?_
  show mmul (toSemi K) n (toF K A') (toF K A) k i = _
  rw [fn_of_mm K n A' A hA' hA h k i hk hi]
  exact idM_symm K k i

/-- **The transpose of an invertible list matrix is invertible.** -/
theorem isInv_tr (n : Nat) (A : List (List S)) (h : WeilLin.IsInv K n A) : WeilLin.IsInv K n (WeilLin.tr K n A) := by
  obtain ⟨hA, B, hB, h1, h2⟩ := h
  exact ⟨dims_tr K n A hA, WeilLin.tr K n B, dims_tr K n B hB, tr_mm_id K n A B hA hB h2, tr_mm_id K n B A hB hA h1⟩

/-- **Perfect pairings are symmetric**: swapping the two factors transposes the pairing matrix. -/
theorem perfect_tr (b b' : Nat) (P : List (List S)) (h : WeilLin.Perfect K b b' P) :
    WeilLin.Perfect K b' b (WeilLin.tr K b P) := by
  obtain ⟨e, hP⟩ := h
  subst e
  exact ⟨rfl, isInv_tr K b P hP⟩

end LibWeilInvT

#print axioms LibWeilInvT.dims_tr
#print axioms LibWeilInvT.idM_symm
#print axioms LibWeilInvT.toF_tr
#print axioms LibWeilInvT.tr_mm_id
#print axioms LibWeilInvT.isInv_tr
#print axioms LibWeilInvT.perfect_tr
