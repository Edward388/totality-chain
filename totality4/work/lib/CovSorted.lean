/-
  lib/CovSorted.lean — T46 shared library: Chebyshev's sum inequality for co-sorted and anti-sorted lists of pairs.

    Sorted2        every later pair is ≥ in both coordinates
    Anti2          every later pair is ≥ in x and ≤ in y
    cov_sorted     Sorted2 l ⇒ Σx · Σy ≤ n · Σxy
    cov_anti       Anti2 l   ⇒ n · Σxy ≤ Σx · Σy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovCheb
import lib.ChebPow

namespace LibCovSorted
open DetChain LibRing YMChain LibPascalLC LibCovId

variable {R : Type} (K : CRing R) (O : ORing K)

def Sorted2 : List (R × R) → Prop
  | [] => True
  | a :: l => (∀ b, List.Mem b l → O.le a.1 b.1 ∧ O.le a.2 b.2) ∧ Sorted2 l

def Anti2 : List (R × R) → Prop
  | [] => True
  | a :: l => (∀ b, List.Mem b l → O.le a.1 b.1 ∧ O.le b.2 a.2) ∧ Anti2 l

theorem covPair_nn_sorted : ∀ l : List (R × R), Sorted2 K O l → O.le K.zero (covPair K l)
  | [], _ => O.le_refl _
  | a :: l, ⟨ha, hl⟩ => by
    have hr := LibCovCheb.covRow_nn K O a l (fun b hb => by
      have h := O.mul_nonneg _ _ (LibChebPow.sub_nn K O (ha b hb).1) (LibChebPow.sub_nn K O (ha b hb).2)
      exact congr_le K O rfl (by unfold sub; lib_ring) h)
    exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hr (covPair_nn_sorted l hl))

theorem covRow_np (a : R × R) : ∀ l : List (R × R),
    (∀ b, List.Mem b l → O.le a.1 b.1 ∧ O.le b.2 a.2) → O.le (covRow K a l) K.zero
  | [], _ => O.le_refl _
  | b :: l, h => by
    have hb := h b (List.Mem.head l)
    have t := O.mul_nonneg _ _ (LibChebPow.sub_nn K O hb.1) (LibChebPow.sub_nn K O hb.2)
    have hr := covRow_np a l (fun c hc => h c (List.Mem.tail b hc))
    have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hr (O.le_refl (K.mul (sub K a.1 b.1) (sub K a.2 b.2)))) t
    show O.le (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l)) K.zero
    exact congr_le K O (by unfold sub; lib_ring) (by unfold sub; lib_ring) s

theorem covPair_np_anti : ∀ l : List (R × R), Anti2 K O l → O.le (covPair K l) K.zero
  | [], _ => O.le_refl _
  | a :: l, ⟨ha, hl⟩ =>
    congr_le K O rfl (by lib_ring) (O.add_le_add _ _ _ _ (covRow_np K O a l ha) (covPair_np_anti l hl))

theorem cov_sorted (l : List (R × R)) (h : Sorted2 K O l) :
    O.le (K.mul (sx K l) (sy K l)) (K.mul (castN K l.length) (sxy K l)) := by
  rw [cov_id K l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (K.mul (sx K l) (sy K l))) (covPair_nn_sorted K O l h))

theorem cov_anti (l : List (R × R)) (h : Anti2 K O l) :
    O.le (K.mul (castN K l.length) (sxy K l)) (K.mul (sx K l) (sy K l)) := by
  rw [cov_id K l]
  exact congr_le K O rfl (by lib_ring)
    (O.add_le_add _ _ _ _ (O.le_refl (K.mul (sx K l) (sy K l))) (covPair_np_anti K O l h))

end LibCovSorted

#print axioms LibCovSorted.covPair_nn_sorted
#print axioms LibCovSorted.covPair_np_anti
#print axioms LibCovSorted.cov_sorted
#print axioms LibCovSorted.cov_anti

#print axioms LibCovSorted.covRow_np
