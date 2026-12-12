/-
  lib/QuadFixed.lean — T46 shared library: the Frobenius-fixed elements of F_p[√n] are exactly the embedded F_p
  (no zero divisors in R, 1 ≠ −1, p = 2m + 1, n^m = −1, a^p = a, b^p = b):
    quad_fixed_iff   (a, b)^p = (a, b) ↔ b = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadNormH90

namespace LibQuadFixed
open DetChain LibRing LibQuadRing

variable {R : Type} (K : CRing R) (n : R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem quad_fixed_iff (hK : NoZD K) (h2 : K.one ≠ K.neg K.one) (m : Nat) (hk : k = 2 * m)
    (hn : pw K n m = K.neg K.one) (a b : R) (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) :
    pw (quad K n) (a, b) (k + 1) = (a, b) ↔ b = K.zero := by
  rw [LibQuadFrob.quad_frob_conj K n k hp hc m hk hn a b ha hb]
  exact ⟨fun h => by
      have e : K.mul (K.add K.one K.one) b = K.zero := by
        have e2 : K.neg b = b := congrArg Prod.snd h
        calc K.mul (K.add K.one K.one) b = K.add b b := by lib_ring
          _ = K.add b (K.neg b) := by rw [e2]
          _ = K.zero := by lib_ring
      cases hK _ _ e with
      | inl h' => exact absurd (calc K.one = K.add (K.add K.one K.one) (K.neg K.one) := by lib_ring
            _ = K.neg K.one := by rw [h']; lib_ring) h2
      | inr h' => exact h',
    fun h => by rw [h]; apply Prod.ext; rfl; show K.neg K.zero = K.zero; lib_ring⟩

end LibQuadFixed

#print axioms LibQuadFixed.quad_fixed_iff
