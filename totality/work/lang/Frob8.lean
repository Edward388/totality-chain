/-
  lang/Frob8 — T48, cycle 824 (step S1 of 256a at p ≡ 3 mod 8): **the Frobenius on a primitive 8th root of unity**.
  In any commutative ring with i² = −1 and s² = −i:
    s8      s⁸ = 1
    frob3   s^(8k+3) = −i·s      (p ≡ 3 mod 8: the Frobenius sends s to −i s = s³)
    frobi3  i^(8k+3) = −i        (and i to −i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.HasseCM
import lang.TwoPower
import lib.RingTac

namespace Frob8

open Frobenius

variable {R : Type} (K : DetChain.CRing R)

theorem pw_one : ∀ k : Nat, pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by
    show K.mul (pw K K.one k) K.one = K.one
    rw [pw_one k]
    exact K.one_mul K.one

/-- **s⁸ = 1** from s² = −i and i² = −1. -/
theorem s8 (i s : R) (hi : K.add (K.mul i i) K.one = K.zero) (hs : K.add (K.mul s s) i = K.zero) : pw K s 8 = K.one := by
  have hss : K.mul s s = K.neg i := DetChain.neg_unique K _ _ hs
  have hii : K.mul i i = K.neg K.one := DetChain.neg_unique K _ _ hi
  calc pw K s 8 = K.mul (K.mul (K.mul s s) (K.mul s s)) (K.mul (K.mul s s) (K.mul s s)) := by
          show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one s) s) s) s) s) s) s) s = _
          lib_ring
    _ = K.mul (K.mul (K.neg i) (K.neg i)) (K.mul (K.neg i) (K.neg i)) := by rw [hss]
    _ = K.mul (K.mul i i) (K.mul i i) := by lib_ring
    _ = K.mul (K.neg K.one) (K.neg K.one) := by rw [hii]
    _ = K.one := by lib_ring

/-- **s^(8k+3) = −i·s**: for p = 8k + 3 the Frobenius x ↦ x^p sends s to −i s. -/
theorem frob3 (i s : R) (hi : K.add (K.mul i i) K.one = K.zero) (hs : K.add (K.mul s s) i = K.zero) (k : Nat) :
    pw K s (8 * k + 3) = K.neg (K.mul i s) := by
  have hss : K.mul s s = K.neg i := DetChain.neg_unique K _ _ hs
  rw [HasseCM.pw_add', ← TwoPower.pwpow, s8 K i s hi hs, pw_one]
  calc K.mul K.one (pw K s 3) = K.mul (K.mul s s) s := by
          show K.mul K.one (K.mul (K.mul (K.mul K.one s) s) s) = _
          lib_ring
    _ = K.mul (K.neg i) s := by rw [hss]
    _ = K.neg (K.mul i s) := by lib_ring

/-- **i^(8k+3) = −i**. -/
theorem frobi3 (i : R) (hi : K.add (K.mul i i) K.one = K.zero) (k : Nat) : pw K i (8 * k + 3) = K.neg i := by
  have hii : K.mul i i = K.neg K.one := DetChain.neg_unique K _ _ hi
  have h4 : pw K i 4 = K.one := by
    calc pw K i 4 = K.mul (K.mul i i) (K.mul i i) := by
            show K.mul (K.mul (K.mul (K.mul K.one i) i) i) i = _
            lib_ring
      _ = K.mul (K.neg K.one) (K.neg K.one) := by rw [hii]
      _ = K.one := by lib_ring
  have h8 : pw K i 8 = K.one := by
    rw [show (8 : Nat) = 4 * 2 from rfl, ← TwoPower.pwpow, h4, pw_one]
  rw [HasseCM.pw_add', ← TwoPower.pwpow, h8, pw_one]
  calc K.mul K.one (pw K i 3) = K.mul (K.mul i i) i := by
          show K.mul K.one (K.mul (K.mul (K.mul K.one i) i) i) = _
          lib_ring
    _ = K.mul (K.neg K.one) i := by rw [hii]
    _ = K.neg i := by lib_ring

end Frob8

#print axioms Frob8.pw_one
#print axioms Frob8.s8
#print axioms Frob8.frob3
#print axioms Frob8.frobi3
