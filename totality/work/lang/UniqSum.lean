/-
  lang/UniqSum — T51 / G4 (b1) at all n, (sw4 s1) generic counting step: **if F a₀ = 1, F a = 0 for a ≠ a₀ and a₀
  occurs once in the list l, then Σ_{a ∈ l} F a = 1**; and a sum of zeros is zero.  Used layer by layer for the nested
  sum over (g, x, c, v).
    zero_sum, uniq_layer, left_ne, right_ne
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.BijCount
import lib.RingTac

namespace UniqSum

open DetChain YMChain FiniteRecChain

local notation "Z" => LibInt.intR

theorem zero_sum {A : Type} (F : A → Int) (h : ∀ a, F a = (Z).zero) : ∀ l : List A, sumK Z F l = (Z).zero
  | [] => rfl
  | a :: l => by
    show (Z).add (F a) (sumK Z F l) = (Z).zero
    rw [h a, zero_sum F h l]
    lib_ring

/-- **unique nonzero term.** -/
theorem uniq_layer {A : Type} [DecidableEq A] (F : A → Int) (a0 : A) (h0 : F a0 = (Z).one)
    (hne : ∀ a, ¬ a = a0 → F a = (Z).zero) (l : List A) (hl : sumK Z (fun a => delta Z a a0) l = (Z).one) :
    sumK Z F l = (Z).one := by
  have e : ∀ a, F a = (Z).mul (delta Z a a0) (F a) := fun a => by
    unfold delta
    by_cases h : a = a0
    · rw [ite_pos' _ _ h]; lib_ring
    · rw [ite_neg' _ _ h, hne a h]; lib_ring
  rw [sumK_ext Z _ _ e l, delta_sum Z F a0 l, hl, h0]
  lib_ring

/-- a product that is not zero has nonzero factors. -/
theorem left_ne (a b : Int) (h : ¬ (Z).mul a b = (Z).zero) : ¬ a = (Z).zero := fun e => h (by rw [e]; lib_ring)

theorem right_ne (a b : Int) (h : ¬ (Z).mul a b = (Z).zero) : ¬ b = (Z).zero := fun e => h (by rw [e]; lib_ring)

end UniqSum

#print axioms UniqSum.zero_sum
#print axioms UniqSum.uniq_layer
#print axioms UniqSum.left_ne
#print axioms UniqSum.right_ne
