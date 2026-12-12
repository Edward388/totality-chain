/-
  lib/OddCharHalf2.lean — T46 shared library (agent2 G529c, G1433): S ≠ 0 ⇔ H ≠ 0 for odd characters in an integral domain.

  In a commutative ring without zero divisors, for odd chi mod p = 2q+1 with chi (b+b) = x2·chi b (LibOddCharHalf):
    s_zero_of_h   H = 0 ∧ 1 − 2x2 ≠ 0 ⇒ S = 0
    h_zero_of_s   S = 0 ∧ x2 ≠ 0 ∧ p ≠ 0 ⇒ H = 0
    s_ne_iff      under x2 ≠ 0, p ≠ 0, 1 − 2x2 ≠ 0:  S ≠ 0 ↔ H ≠ 0
  (S = Σ_{a<p} a chi a = p·B_{1,chi}, H = Σ_{b≤q} chi b.) So nonvanishing of B_{1,chi} may be checked on the half sum.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.OddCharHalf

namespace LibOddCharHalf2
open DetChain LibRing LibOddCharHalf

variable {R : Type} (K : CRing R) (hK : NoZD K)

include hK in
theorem s_zero_of_h (chi : Nat → R) (x2 : R) (q : Nat) (hodd : ∀ a b, a + b = q + q + 1 → chi a = K.neg (chi b))
    (htwo : ∀ b, chi (b + b) = K.mul x2 (chi b)) (h1 : K.add K.one (K.neg (K.add x2 x2)) ≠ K.zero)
    (hH : H K chi q = K.zero) : S K chi q = K.zero := by
  have hr := s_rel K chi x2 q hodd htwo
  rw [hH] at hr
  have e : K.mul (S K chi q) (K.add K.one (K.neg (K.add x2 x2))) = K.zero := by
    generalize S K chi q = s at hr ⊢
    calc K.mul s (K.add K.one (K.neg (K.add x2 x2)))
        = K.add s (K.neg (K.add (K.mul (K.add x2 x2) s) (K.mul x2 (K.mul (castN K (q + q + 1)) K.zero)))) := by lib_ring
      _ = K.add s (K.neg s) := by rw [← hr]
      _ = K.zero := by lib_ring
  cases hK _ _ e with
  | inl h => exact h
  | inr h => exact absurd h h1

include hK in
theorem h_zero_of_s (chi : Nat → R) (x2 : R) (q : Nat) (hodd : ∀ a b, a + b = q + q + 1 → chi a = K.neg (chi b))
    (htwo : ∀ b, chi (b + b) = K.mul x2 (chi b)) (hx : x2 ≠ K.zero) (hp : castN K (q + q + 1) ≠ K.zero)
    (hS : S K chi q = K.zero) : H K chi q = K.zero := by
  have hr := s_rel K chi x2 q hodd htwo
  rw [hS] at hr
  have e : K.mul x2 (K.mul (castN K (q + q + 1)) (H K chi q)) = K.zero := by
    generalize K.mul x2 (K.mul (castN K (q + q + 1)) (H K chi q)) = y at hr ⊢
    calc y = K.add (K.mul (K.add x2 x2) K.zero) y := by lib_ring
      _ = K.zero := hr.symm
  cases hK _ _ e with
  | inl h => exact absurd h hx
  | inr h =>
    cases hK _ _ h with
    | inl h' => exact absurd h' hp
    | inr h' => exact h'

include hK in
theorem s_ne_iff (chi : Nat → R) (x2 : R) (q : Nat) (hodd : ∀ a b, a + b = q + q + 1 → chi a = K.neg (chi b))
    (htwo : ∀ b, chi (b + b) = K.mul x2 (chi b)) (hx : x2 ≠ K.zero) (hp : castN K (q + q + 1) ≠ K.zero)
    (h1 : K.add K.one (K.neg (K.add x2 x2)) ≠ K.zero) :
    S K chi q ≠ K.zero ↔ H K chi q ≠ K.zero :=
  ⟨fun hS hH => hS (s_zero_of_h K hK chi x2 q hodd htwo h1 hH),
   fun hH hS => hH (h_zero_of_s K hK chi x2 q hodd htwo hx hp hS)⟩

end LibOddCharHalf2

#print axioms LibOddCharHalf2.s_zero_of_h
#print axioms LibOddCharHalf2.h_zero_of_s
#print axioms LibOddCharHalf2.s_ne_iff
