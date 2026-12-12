/-
  ns/AsumAbsorb.lean — T37 (goal G859c2-s3i, amplification step (4)): absorbing the cubic term step by step.
  If on each step t < n the cubic term splits as 2c·A_t·Z_t ≤ ν²·A_t + 2·B_t with B_t ≥ 0, then (any data, any
  truncation)
      h·ν²·Σ_{t<n} A_{t+1} ≤ 2ν·Z₀ + h·ν²·A₀ + 2h·Σ_{t<n} B_t.
  The split holds with B_t = 0 on steps with Z_t ≤ Zb, 2c·Zb ≤ ν², and with B_t = c·A_t·Z_t on the other steps,
  so the open bound G859c2-s3i is the cubic sum over the bad steps only (Z_t > ν²/(2c)).
    sum_absorb, asum_absorb, absorb_pt, asum_bad
  Lean 4 core plus ns/AsumZb.
-/
import ns.AsumZb

namespace AsumAbsorb
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic AsumZb

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- Summing the per-step split of the cubic term. -/
theorem sum_absorb (ν c : R) (A Z B : Nat → R) :
    ∀ n, (∀ t, t < n → Le K O.toCone (K.mul (K.add c c) (K.mul (A t) (Z t)))
        (K.add (K.mul (K.mul ν ν) (A t)) (K.add (B t) (B t)))) →
      Le K O.toCone (K.mul (K.add c c) (sumN K (fun t => K.mul (A t) (Z t)) n))
        (K.add (K.mul (K.mul ν ν) (sumN K A n)) (K.add (sumN K B n) (sumN K B n)))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (K.mul (K.add c c) K.zero) K.zero = K.add (K.mul (K.mul ν ν) K.zero) (K.add K.zero K.zero)
      lib_ring⟩
  | n + 1, h => by
    have ih := sum_absorb ν c A Z B n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have s := le_add' K O.toCone _ _ _ _ ih (h n (Nat.lt_succ_self n))
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) (le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ ?_))
    · show K.mul (K.add c c) (K.add (sumN K (fun t => K.mul (A t) (Z t)) n) (K.mul (A n) (Z n)))
        = K.add (K.mul (K.add c c) (sumN K (fun t => K.mul (A t) (Z t)) n)) (K.mul (K.add c c) (K.mul (A n) (Z n)))
      lib_ring
    · show K.add (K.add (K.mul (K.mul ν ν) (sumN K A n)) (K.add (sumN K B n) (sumN K B n)))
          (K.add (K.mul (K.mul ν ν) (A n)) (K.add (B n) (B n)))
        = K.add (K.mul (K.mul ν ν) (K.add (sumN K A n) (A n)))
          (K.add (K.add (sumN K B n) (B n)) (K.add (sumN K B n) (B n)))
      lib_ring

/-- **Σ A from the absorbed cubic term.** -/
theorem asum_absorb (ν h c : R) (Z A B : Nat → R) (hν : O.nn ν) (hh : O.nn h)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (n : Nat)
    (split : ∀ t, t < n → Le K O.toCone (K.mul (K.add c c) (K.mul (A t) (Z t)))
        (K.add (K.mul (K.mul ν ν) (A t)) (K.add (B t) (B t)))) :
    Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))
      (K.add (K.mul (K.add ν ν) (Z 0))
        (K.add (K.mul (K.mul h (K.mul ν ν)) (A 0)) (K.mul (K.add h h) (sumN K B n)))) := by
  have tel := asum_cubic K O ν h c Z A step n
  have t2 := le_add' K O.toCone _ _ _ _ tel tel
  have m1 := le_mul_nn K O.toCone h _ _ hh (sum_absorb K O ν c A Z B n split)
  have m3 := le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν hν))
    (sum_shift_le K O A hA n)
  -- (νZ₀ + hc·S) + (νZ₀ + hc·S) = 2νZ₀ + h·((c+c)·S) ≤ 2νZ₀ + h·(ν²ΣA + 2ΣB) ≤ 2νZ₀ + hν²(A₀ + T) + 2hΣB
  have u2 : Le K O.toCone
      (K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (sumN K (fun t => K.mul (A t) (Z t)) n)))
        (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (sumN K (fun t => K.mul (A t) (Z t)) n))))
      (K.add (K.add (K.mul (K.add ν ν) (Z 0))
        (K.add (K.mul (K.mul h (K.mul ν ν)) (A 0)) (K.mul (K.add h h) (sumN K B n))))
        (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))) := by
    have a1 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (K.add ν ν) (Z 0))) m1
    have a2 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.add (K.mul (K.add ν ν) (Z 0))
      (K.mul h (K.add (sumN K B n) (sumN K B n))))) m3
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
      (le_trans' K O.toCone _ _ _ a1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
        (le_trans' K O.toCone _ _ _ a2 (le_of_eq3 K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · lib_ring
  have u3 := le_trans' K O.toCone _ _ _ t2 u2
  have hZn : O.nn (K.add (K.mul ν (Z n)) (K.mul ν (Z n))) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ n)) (O.nn_mul _ _ hν (hZ n))
  have u4 : Le K O.toCone
      (K.add (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))
        (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
      (K.add (K.add (K.mul ν (Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
        (K.add (K.mul ν (Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))) :=
    ⟨K.add (K.mul ν (Z n)) (K.mul ν (Z n)), hZn, by lib_ring⟩
  exact add_cancel K O _ (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)) _
    (le_trans' K O.toCone _ _ _ u4 u3)

/-- The per-step split: B = 0 below the level Zb (2c·Zb ≤ ν²), B = c·A·Z above it. -/
theorem absorb_pt (ν c Zb a z b : R) (hν : O.nn ν) (hc : O.nn c) (ha : O.nn a)
    (hcz : Le K O.toCone (K.mul (K.add c c) Zb) (K.mul ν ν))
    (hb : (Le K O.toCone z Zb ∧ b = K.zero) ∨ b = K.mul c (K.mul a z)) :
    Le K O.toCone (K.mul (K.add c c) (K.mul a z)) (K.add (K.mul (K.mul ν ν) a) (K.add b b)) := by
  cases hb with
  | inl h =>
    obtain ⟨hz, hb0⟩ := h
    have m1 := le_mul_nn K O.toCone (K.mul (K.add c c) a) _ _ (O.nn_mul _ _ (O.nn_add _ _ hc hc) ha) hz
    have m2 := le_mul_nn K O.toCone a _ _ ha hcz
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
      (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
        (le_trans' K O.toCone _ _ _ m2 (le_of_eq3 K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · rw [hb0]; lib_ring
  | inr h =>
    exact ⟨K.mul (K.mul ν ν) a, O.nn_mul _ _ (O.nn_mul _ _ hν hν) ha, by rw [h]; lib_ring⟩

/-- **Σ A is bounded by the cubic sum over the bad steps (Z_t above ν²/(2c)) only.** -/
theorem asum_bad (ν h c Zb : R) (Z A B : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (hcz : Le K O.toCone (K.mul (K.add c c) Zb) (K.mul ν ν)) (n : Nat)
    (hB : ∀ t, t < n → (Le K O.toCone (Z t) Zb ∧ B t = K.zero) ∨ B t = K.mul c (K.mul (A t) (Z t))) :
    Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))
      (K.add (K.mul (K.add ν ν) (Z 0))
        (K.add (K.mul (K.mul h (K.mul ν ν)) (A 0)) (K.mul (K.add h h) (sumN K B n)))) :=
  asum_absorb K O ν h c Z A B hν hh hZ hA step n
    (fun t ht => absorb_pt K O ν c Zb (A t) (Z t) (B t) hν hc (hA t) hcz (hB t ht))

end Ring

end AsumAbsorb

#print axioms AsumAbsorb.sum_absorb
#print axioms AsumAbsorb.asum_absorb
#print axioms AsumAbsorb.absorb_pt
#print axioms AsumAbsorb.asum_bad
