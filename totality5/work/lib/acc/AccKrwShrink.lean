/-
  lib/acc/AccKrwShrink.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 106 (K3 of round 105):
  KrwStep (AccKrwCond) from a shrinkage hypothesis. Shrink O F A says: from every formula G for F (k+1) one gets a
  formula G' for F k with A·lvO G' ≤ lvO G (a restriction that keeps F k and divides the leaves by A). Then
  KrwStep O F A holds (shrink_krw) and every formula for F k has at least A^k·X0 leaves (shrink_lb). The ACC0
  obstacle is exactly the shrinkage: MOD gates do not shrink under restrictions (Γ_ACC = 1, round 89, wall W12),
  so Shrink with A above t is the open input.
    Shrink, shrink_krw, shrink_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwCond

namespace LibAccKrwShrink
open LibAccMagLocal LibAccMagDnf2 LibAccKrwIter LibAccKrwCond

/-- shrinkage: every formula for F (k+1) yields a formula for F k with A times fewer leaves. -/
def Shrink (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A : Nat) : Prop :=
  ∀ k (G : OF), (∀ x, evO O x G = F (k + 1) x) → ∃ G' : OF, (∀ x, evO O x G' = F k x) ∧ A * lvO G' ≤ lvO G

/-- **Shrinkage gives the composition step.** -/
theorem shrink_krw (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A : Nat) (h : Shrink O F A) :
    KrwStep O F A := fun k _ hX G hG =>
  match h k G hG with
  | ⟨G', hG', hl⟩ => Nat.le_trans (Nat.mul_le_mul_left A (hX G' hG')) hl

/-- **Iterated lower bound from shrinkage.** -/
theorem shrink_lb (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A X0 : Nat) (h : Shrink O F A)
    (h0 : LB O (F 0) X0) (k : Nat) : LB O (F k) (pw A k * X0) :=
  krw_lb O F A X0 (shrink_krw O F A h) h0 k

end LibAccKrwShrink

#print axioms LibAccKrwShrink.shrink_krw
#print axioms LibAccKrwShrink.shrink_lb
