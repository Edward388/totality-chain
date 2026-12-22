/-
  lib/acc/AccShrinkAvg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 119: the shrinkage
  hypothesis from disjoint restrictions. If b > 0 substitutions ρ 0 … ρ (b−1), each variable kept by at most one of
  them, turn every formula for F (k+1) into a formula for F k, then Shrink O F b holds (shrink_of_restrict): the
  restriction with the fewest leaves (exists_min, a constructive minimum over a finite range) has at most a 1/b
  share of the leaves (AccKrwAvg.lv_sum). This is the exact case A = b of Shrink (round 109/110, wall W27); a
  family needing A > b must use restrictions that are not disjoint.
    exists_min, shrink_of_restrict
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwAvg

namespace LibAccShrinkAvg
open LibAccMagLocal LibAccMagDnf2 LibAccSig3OF LibAccKrwShrink LibAccKrwAvg

theorem exists_min (a : Nat → Nat) : ∀ b, ∃ j, j < b + 1 ∧ ∀ i, i < b + 1 → a j ≤ a i
  | 0 => ⟨0, Nat.zero_lt_one, fun i hi => match i, hi with
      | 0, _ => Nat.le_refl _
      | i + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero i)⟩
  | b + 1 => match exists_min a b with
    | ⟨j, hj, hm⟩ => (Nat.lt_or_ge (a (b + 1)) (a j)).elim
      (fun h => ⟨b + 1, Nat.lt_succ_self _, fun i hi => (Nat.lt_or_ge i (b + 1)).elim
        (fun hi' => Nat.le_trans (Nat.le_of_lt h) (hm i hi'))
        (fun hi' => (Nat.le_antisymm (Nat.le_of_lt_succ hi) hi') ▸ Nat.le_refl _)⟩)
      (fun h => ⟨j, Nat.lt_succ_of_lt hj, fun i hi => (Nat.lt_or_ge i (b + 1)).elim
        (fun hi' => hm i hi')
        (fun hi' => (Nat.le_antisymm (Nat.le_of_lt_succ hi) hi') ▸ h)⟩)

/-- **Shrinkage from disjoint restrictions.** -/
theorem shrink_of_restrict (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (c : Nat)
    (ρ : Nat → Nat → Bool ⊕ Nat) (hρ : ∀ i, sumB (fun j => lvO (litOF (ρ j i))) (c + 1) ≤ 1)
    (hF : ∀ k (G : OF), (∀ x, evO O x G = F (k + 1) x) → ∀ j, j < c + 1 → ∀ x, evO O x (subst (ρ j) G) = F k x) :
    Shrink O F (c + 1) := fun k G hG =>
  match exists_min (fun j => lvO (subst (ρ j) G)) c with
  | ⟨j, hj, hm⟩ => ⟨subst (ρ j) G, hF k G hG j hj,
      Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _))
        (Nat.le_trans (sumB_ge _ _ (c + 1) hm) (lv_sum ρ (c + 1) hρ G))⟩

end LibAccShrinkAvg

#print axioms LibAccShrinkAvg.exists_min
#print axioms LibAccShrinkAvg.shrink_of_restrict
