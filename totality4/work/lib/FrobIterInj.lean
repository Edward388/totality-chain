/-
  lib/FrobIterInj.lean — T46 shared library: the iterated Frobenius is injective (no zero divisors, characteristic p):
    frob_iter_inj   x^(p^n) = y^(p^n) ⇒ x = y
    fix_sub         c^(p^(a+b)) = c and c^(p^a) = c ⇒ c^(p^b) = c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobOrbit

namespace LibFrobIterInj
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem frob_iter_inj (hK : NoZD K) (x y : R) : ∀ n, pw K x ((k + 1) ^ n) = pw K y ((k + 1) ^ n) → x = y
  | 0, h => by
    have h1 : pw K x 1 = pw K y 1 := h
    rw [LibPtFrobRoot.pw_one, LibPtFrobRoot.pw_one] at h1; exact h1
  | n + 1, h => by
    have h' : pw K (pw K x ((k + 1) ^ n)) (k + 1) = pw K (pw K y ((k + 1) ^ n)) (k + 1) := by
      rw [← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r]; exact h
    exact frob_iter_inj hK x y n (LibPtFrobInj.frob_inj K k hp hc hK _ _ h')

include hp hc in
/-- **c^(p^(a+b)) = c, c^(p^a) = c ⇒ c^(p^b) = c.** -/
theorem fix_sub (hK : NoZD K) (c : R) (a b : Nat) (hab : pw K c ((k + 1) ^ (a + b)) = c)
    (ha : pw K c ((k + 1) ^ a) = c) : pw K c ((k + 1) ^ b) = c := by
  apply frob_iter_inj K k hp hc hK _ _ a
  rw [← LibEuler.pw_mul_r, ← LibFrobOrbit.pow_add', show b + a = a + b from Nat.add_comm b a, hab, ha]

end LibFrobIterInj

#print axioms LibFrobIterInj.frob_iter_inj
#print axioms LibFrobIterInj.fix_sub
