/-
  ns/AsumSup.lean — T37 (goal G859c2-s3i, cover step (5)): weighting the bad steps by the enstrophy itself.
  If every nonzero B_t is at most M and sits on a step with Z_t ≥ Zb, then Zb·Σ B ≤ M·Σ Z (no counting needed).
  With ns/AsumAbsorb.asum_bad (B_t = c·A_t·Z_t on the steps above Zb, 2c·Zb ≤ ν²):
      Zb·h·ν²·Σ_{t<n} A_{t+1} ≤ Zb·(2ν·Z₀ + h·ν²·A₀) + 2h·M·Σ_{t<n} Z_t,
  and h·ν·Σ Z is the energy dissipation. So the open bound G859c2-s3i needs only a pointwise bound M on the
  cubic term c·A_t·Z_t at the steps where Z_t > ν²/(2c).
    sum_weight, asum_sup
  Lean 4 core plus ns/AsumAbsorb.
-/
import ns.AsumAbsorb

namespace AsumSup
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic AsumZb AsumAbsorb

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **Zb·Σ B ≤ M·Σ Z** when each B_t is 0 or (≤ M on a step with Z_t ≥ Zb). -/
theorem sum_weight (M Zb : R) (B Z : Nat → R) (hM : O.nn M) (hZb : O.nn Zb) (hZ : ∀ t, O.nn (Z t)) :
    ∀ n, (∀ t, t < n → B t = K.zero ∨ (Le K O.toCone (B t) M ∧ Le K O.toCone Zb (Z t))) →
      Le K O.toCone (K.mul Zb (sumN K B n)) (K.mul M (sumN K Z n))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (K.mul Zb K.zero) K.zero = K.mul M K.zero
      lib_ring⟩
  | n + 1, h => by
    have ih := sum_weight M Zb B Z hM hZb hZ n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have st : Le K O.toCone (K.mul Zb (B n)) (K.mul M (Z n)) := by
      cases h n (Nat.lt_succ_self n) with
      | inl h0 => exact ⟨K.mul M (Z n), O.nn_mul _ _ hM (hZ n), by rw [h0]; lib_ring⟩
      | inr h1 =>
        have m1 := le_mul_nn K O.toCone Zb _ _ hZb h1.1
        have m2 := le_mul_nn K O.toCone M _ _ hM h1.2
        exact le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) m2)
    have s := le_add' K O.toCone _ _ _ _ ih st
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) (le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ ?_))
    · show K.mul Zb (K.add (sumN K B n) (B n)) = K.add (K.mul Zb (sumN K B n)) (K.mul Zb (B n))
      lib_ring
    · show K.add (K.mul M (sumN K Z n)) (K.mul M (Z n)) = K.mul M (K.add (sumN K Z n) (Z n))
      lib_ring

/-- **Σ A from a pointwise bound M of the cubic term on the bad steps.** -/
theorem asum_sup (ν h c Zb M : R) (Z A B : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hc : O.nn c)
    (hZb : O.nn Zb) (hM : O.nn M) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (hcz : Le K O.toCone (K.mul (K.add c c) Zb) (K.mul ν ν)) (n : Nat)
    (hB : ∀ t, t < n → (Le K O.toCone (Z t) Zb ∧ B t = K.zero) ∨
      (B t = K.mul c (K.mul (A t) (Z t)) ∧ Le K O.toCone (B t) M ∧ Le K O.toCone Zb (Z t))) :
    Le K O.toCone (K.mul Zb (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
      (K.add (K.mul Zb (K.add (K.mul (K.add ν ν) (Z 0)) (K.mul (K.mul h (K.mul ν ν)) (A 0))))
        (K.mul (K.add h h) (K.mul M (sumN K Z n)))) := by
  have hb1 : ∀ t, t < n → (Le K O.toCone (Z t) Zb ∧ B t = K.zero) ∨ B t = K.mul c (K.mul (A t) (Z t)) :=
    fun t ht => match hB t ht with
      | Or.inl x => Or.inl x
      | Or.inr x => Or.inr x.1
  have hb2 : ∀ t, t < n → B t = K.zero ∨ (Le K O.toCone (B t) M ∧ Le K O.toCone Zb (Z t)) :=
    fun t ht => match hB t ht with
      | Or.inl x => Or.inl x.2
      | Or.inr x => Or.inr x.2
  have a := asum_bad K O ν h c Zb Z A B hν hh hc hZ hA step hcz n hb1
  have m1 := le_mul_nn K O.toCone Zb _ _ hZb a
  have w := le_mul_nn K O.toCone (K.add h h) _ _ (O.nn_add _ _ hh hh) (sum_weight K O M Zb B Z hM hZb hZ n hb2)
  have s := le_add' K O.toCone _ _ _ _
    (le_refl' K O.toCone (K.mul Zb (K.add (K.mul (K.add ν ν) (Z 0)) (K.mul (K.mul h (K.mul ν ν)) (A 0))))) w
  refine le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) s)
  lib_ring

end Ring

end AsumSup

#print axioms AsumSup.sum_weight
#print axioms AsumSup.asum_sup
