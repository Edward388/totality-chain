/-
  ns/BaselQ.lean — T37 cycle 942 (goal G624c, piece 2): the Basel partial sums over an ordered field (ℚ included):
    Σ_{n<N} 1/(n+1)² ≤ 2   for every N,
  from TeleSum.basel_le with w_n = 1/(n+1): the step 1/(n+2)² + 1/(n+2) + 1/((n+1)(n+2)²) = 1/(n+1) is checked
  after multiplying by (n+1)(n+2)² ≠ 0 (no zero divisors), and inverses of positive elements are nonnegative.

  Lean 4 core plus ns/TeleSum (basel_le), ns/GoodModesQ (cast_succ_ne, mul_ne, nn_cast), lib/RingTac.
-/
import ns.TeleSum
import ns.GoodModesQ

namespace BaselQ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge TeleSum GoodModesQ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem inv_nn (inv : R → R) (y : R) (hy : O.nn y) (hyi : K.mul y (inv y) = K.one) : O.nn (inv y) := by
  have e : inv y = K.mul y (K.mul (inv y) (inv y)) := by
    calc inv y = K.mul (K.mul y (inv y)) (inv y) := by rw [hyi, K.one_mul]
      _ = _ := by lib_ring
  rw [e]; exact O.nn_mul _ _ hy (O.nn_sq _)

theorem cancel (c x y : R) (hc : c ≠ K.zero) (h : K.mul c x = K.mul c y) : x = y := by
  have e : K.mul c (K.add x (K.neg y)) = K.zero := by
    have : K.mul c (K.add x (K.neg y)) = K.add (K.mul c x) (K.neg (K.mul c y)) := by lib_ring
    rw [this, h]; lib_ring
  cases O.noZD _ _ e with
  | inl h0 => exact absurd h0 hc
  | inr h0 =>
    calc x = K.add (K.add x (K.neg y)) y := by lib_ring
      _ = y := by rw [h0]; lib_ring

theorem basel (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero) (N : Nat) :
    Le K O.toCone (sumN K (fun n => inv (K.mul (castN K (n + 1)) (castN K (n + 1)))) N) (K.add K.one K.one) := by
  have hA : ∀ n, castN K (n + 1) ≠ K.zero := fun n => cast_succ_ne K O h10 n
  have hAn : ∀ n, O.nn (castN K (n + 1)) := fun n => RatModel.nn_cast K O.toCone (n + 1)
  refine basel_le K O.toCone (fun n => inv (K.mul (castN K (n + 1)) (castN K (n + 1)))) (fun n => inv (castN K (n + 1)))
    (fun n => inv_nn K O inv _ (hAn n) (mul_inv _ (hA n))) ?_ ?_ ?_ N
  · -- w_0 = inv 1 = 1
    show inv (K.add K.one K.zero) = K.one
    have h1 : K.add K.one K.zero = K.one := by lib_ring
    rw [h1]
    have := mul_inv K.one h10
    rw [K.one_mul] at this; exact this
  · refine ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (inv (K.mul (K.add K.one K.zero) (K.add K.one K.zero))) K.zero = K.one
    have h1 : K.mul (K.add K.one K.zero) (K.add K.one K.zero) = K.one := by lib_ring
    rw [h1]
    have := mul_inv K.one h10
    rw [K.one_mul] at this; rw [this]; lib_ring
  · intro n
    generalize hA' : castN K (n + 1) = A
    have hB : castN K (n + 1 + 1) = K.add K.one A := by rw [← hA']; rfl
    rw [hB]
    have A0 : A ≠ K.zero := by rw [← hA']; exact hA n
    have B0 : K.add K.one A ≠ K.zero := by rw [← hB]; exact hA (n + 1)
    have An : O.nn A := by rw [← hA']; exact hAn n
    generalize hBdef : K.add K.one A = B at B0 ⊢
    have Bn : O.nn B := by rw [← hBdef]; exact O.nn_add _ _ (RatModel.nn_one' K O.toCone) An
    have BB0 : K.mul B B ≠ K.zero := mul_ne K O _ _ B0 B0
    have c0 : K.mul A (K.mul B B) ≠ K.zero := mul_ne K O _ _ A0 BB0
    have iA := mul_inv A A0
    have iB := mul_inv B B0
    have iBB := mul_inv _ BB0
    have ic := mul_inv _ c0
    refine ⟨inv (K.mul A (K.mul B B)), inv_nn K O inv _ (O.nn_mul _ _ An (O.nn_mul _ _ Bn Bn)) ic, ?_⟩
    apply cancel K O (K.mul A (K.mul B B)) _ _ c0
    generalize inv A = wA at iA ⊢
    generalize inv B = wB at iB ⊢
    generalize inv (K.mul B B) = zB at iBB ⊢
    generalize inv (K.mul A (K.mul B B)) = d at ic ⊢
    -- c(zB + wB + d) = A + A B + 1 = B² = c wA   (B = 1 + A)
    calc K.mul (K.mul A (K.mul B B)) (K.add (K.add zB wB) d)
        = K.add (K.add (K.mul A (K.mul (K.mul B B) zB)) (K.mul (K.mul A B) (K.mul B wB))) (K.mul (K.mul A (K.mul B B)) d) := by lib_ring
      _ = K.add (K.add A (K.mul A B)) K.one := by rw [iBB, iB, ic]; lib_ring
      _ = K.mul (K.mul B B) (K.mul A wA) := by rw [iA, ← hBdef]; lib_ring
      _ = _ := by lib_ring

end Gen

end BaselQ

#print axioms BaselQ.inv_nn
#print axioms BaselQ.cancel
#print axioms BaselQ.basel
