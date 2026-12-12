/-
  ns/AsumZb.lean — T37 (goal G859c2-s3i, criterion): a discrete Prodi–Serrin-type criterion. If the enstrophy stays
  below Zb with 2c·Zb ≤ ν² on the steps t < n (any data, any truncation), then
      h·ν²·Σ_{t<n} A_{t+1} ≤ 2ν·Z₀ + h·ν²·A₀,
  from the telescoped step (ns/AsumCubic): the cubic sum h·c·Σ A_t Z_t is at most (h·ν²/2)·Σ A_t. So the open bound
  G859c2-s3i holds as long as Z ≤ ν²/(2c), and fails only through enstrophy growth above that level.
    sum_nn, sum_shift, sum_shift_le, sum_mul_le, add_cancel, asum_zb
  Lean 4 core plus ns/AsumCubic.
-/
import ns.AsumCubic

namespace AsumZb
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_nn (A : Nat → R) (hA : ∀ t, O.nn (A t)) : ∀ n, O.nn (sumN K A n)
  | 0 => O.nn_zero
  | n + 1 => O.nn_add _ _ (sum_nn A hA n) (hA n)

theorem sum_shift (A : Nat → R) : ∀ n, sumN K A (n + 1) = K.add (A 0) (sumN K (fun t => A (t + 1)) n)
  | 0 => by show K.add K.zero (A 0) = K.add (A 0) K.zero; lib_ring
  | n + 1 => by
    have ih := sum_shift A n
    show K.add (sumN K A (n + 1)) (A (n + 1)) = K.add (A 0) (K.add (sumN K (fun t => A (t + 1)) n) (A (n + 1)))
    rw [ih]; lib_ring

theorem sum_shift_le (A : Nat → R) (hA : ∀ t, O.nn (A t)) (n : Nat) :
    Le K O.toCone (sumN K A n) (K.add (A 0) (sumN K (fun t => A (t + 1)) n)) := by
  cases n with
  | zero => exact ⟨A 0, hA 0, by show K.add K.zero (A 0) = K.add (A 0) K.zero; lib_ring⟩
  | succ m =>
    rw [sum_shift K A m]
    refine ⟨A (m + 1), hA (m + 1), ?_⟩
    show K.add (K.add (A 0) (sumN K (fun t => A (t + 1)) m)) (A (m + 1))
      = K.add (A 0) (K.add (sumN K (fun t => A (t + 1)) m) (A (m + 1)))
    lib_ring

theorem sum_mul_le (A Z : Nat → R) (Zb : R) (hA : ∀ t, O.nn (A t)) :
    ∀ n, (∀ t, t < n → Le K O.toCone (Z t) Zb) →
      Le K O.toCone (sumN K (fun t => K.mul (A t) (Z t)) n) (K.mul Zb (sumN K A n))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul Zb K.zero; lib_ring⟩
  | n + 1, h => by
    have ih := sum_mul_le A Z Zb hA n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hz := le_mul_nn K O.toCone (A n) _ _ (hA n) (h n (Nat.lt_succ_self n))
    have s := le_add' K O.toCone _ _ _ _ ih hz
    refine le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ ?_)
    show K.add (K.mul Zb (sumN K A n)) (K.mul (A n) Zb) = K.mul Zb (K.add (sumN K A n) (A n))
    lib_ring

theorem add_cancel (x y z : R) (h : Le K O.toCone (K.add x y) (K.add z y)) : Le K O.toCone x z := by
  obtain ⟨e, he, ee⟩ := h
  refine ⟨e, he, ?_⟩
  calc K.add x e = K.add (K.add (K.add x y) e) (K.neg y) := by lib_ring
    _ = K.add (K.add z y) (K.neg y) := by rw [ee]
    _ = z := by lib_ring

/-- **Σ A is bounded while Z ≤ Zb, 2c·Zb ≤ ν².** -/
theorem asum_zb (ν h c Zb : R) (Z A : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (hcz : Le K O.toCone (K.mul (K.add c c) Zb) (K.mul ν ν)) (n : Nat)
    (hZb : ∀ t, t < n → Le K O.toCone (Z t) Zb) :
    Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))
      (K.add (K.mul (K.add ν ν) (Z 0)) (K.mul (K.mul h (K.mul ν ν)) (A 0))) := by
  have tel := asum_cubic K O ν h c Z A step n
  have hS : O.nn (sumN K A n) := sum_nn K O A hA n
  have m1 := le_mul_nn K O.toCone (K.mul h c) _ _ (O.nn_mul _ _ hh hc) (sum_mul_le K O A Z Zb hA n hZb)
  -- 2·(h·c·Zb·S) ≤ h·ν²·S
  have m2 := le_mul_nn K O.toCone (K.mul h (sumN K A n)) _ _ (O.nn_mul _ _ hh hS) hcz
  have m3 := le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν hν)) (sum_shift_le K O A hA n)
  -- 2νZ_n + 2hν²T ≤ 2νZ₀ + 2hc·ΣAZ ≤ 2νZ₀ + hν²·S ≤ 2νZ₀ + hν²(A₀ + T)
  have t2 := le_add' K O.toCone _ _ _ _ tel tel
  have u1 := le_trans' K O.toCone _ _ _ t2 (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z 0))) m1)
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z 0))) m1))
  have u2 : Le K O.toCone
      (K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (K.mul Zb (sumN K A n))))
        (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (K.mul Zb (sumN K A n)))))
      (K.add (K.mul (K.add ν ν) (Z 0)) (K.add (K.mul (K.mul h (K.mul ν ν)) (A 0))
        (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))) := by
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
      (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (K.add ν ν) (Z 0)))
        (le_trans' K O.toCone _ _ _ m2 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
          (le_trans' K O.toCone _ _ _ m3 (le_of_eq3 K O _ _ ?_)))))
    · lib_ring
    · lib_ring
    · lib_ring
  have u3 := le_trans' K O.toCone _ _ _ u1 u2
  -- drop 2νZ_n ≥ 0 and cancel hν²T
  have hZn : O.nn (K.add (K.mul ν (Z n)) (K.mul ν (Z n))) := O.nn_add _ _ (O.nn_mul _ _ hν (hZ n)) (O.nn_mul _ _ hν (hZ n))
  have u4 : Le K O.toCone
      (K.add (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))
        (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
      (K.add (K.add (K.mul ν (Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
        (K.add (K.mul ν (Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))) :=
    ⟨K.add (K.mul ν (Z n)) (K.mul ν (Z n)), hZn, by lib_ring⟩
  have u5 := le_trans' K O.toCone _ _ _ u4 u3
  refine add_cancel K O _ (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)) _ ?_
  refine le_trans' K O.toCone _ _ _ u5 (le_of_eq3 K O _ _ ?_)
  lib_ring

end Ring

end AsumZb

#print axioms AsumZb.sum_nn
#print axioms AsumZb.sum_shift
#print axioms AsumZb.sum_shift_le
#print axioms AsumZb.sum_mul_le
#print axioms AsumZb.add_cancel
#print axioms AsumZb.asum_zb
