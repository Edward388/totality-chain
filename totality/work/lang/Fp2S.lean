/-
  lang/Fp2S — T48, cycle 826 (step S2 of 256a at p ≡ 3 mod 8): **the 8th root of unity s in 𝔽_p[i]**.
  Over any commutative ring K, in K[i] = Quad.quad K (−1):
    i_sq     i² + 1 = 0 for i = (0, 1)
    s_sq     if r² + 2 = 0 and 2h = 1 in K, then s = (rh, rh) satisfies s² + i = 0
    frob_s   s^(8k+3) = −i·s      (Frob8.frob3: the Frobenius of 𝔽_(p²) at p = 8k + 3)
    frob_i   i^(8k+3) = −i        (Frob8.frobi3)
  For p ≡ 3 (mod 8), −2 is a square in 𝔽_p, so r exists and 𝔽_(p²) = 𝔽_p[i] contains s with s² = −i.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Frob8
import lang.Quad

namespace Fp2S

open Quad

variable {R : Type} (K : DetChain.CRing R)

/-- K[i] with i² = −1. -/
abbrev Ki : DetChain.CRing (R × R) := quad K (K.neg K.one)

/-- **i² + 1 = 0** for i = (0, 1). -/
theorem i_sq : (Ki K).add ((Ki K).mul (K.zero, K.one) (K.zero, K.one)) (Ki K).one = (Ki K).zero := by
  apply Prod.ext
  · show K.add (K.add (K.mul K.zero K.zero) (K.mul (K.neg K.one) (K.mul K.one K.one))) K.one = K.zero
    lib_ring
  · show K.add (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) K.zero = K.zero
    lib_ring

/-- **s² + i = 0** for s = (rh, rh), when r² + 2 = 0 and 2h = 1. -/
theorem s_sq (r h : R) (hr : K.add (K.mul r r) (K.add K.one K.one) = K.zero) (hh : K.add h h = K.one) :
    (Ki K).add ((Ki K).mul (K.mul r h, K.mul r h) (K.mul r h, K.mul r h)) (K.zero, K.one) = (Ki K).zero := by
  have hr' : K.mul r r = K.neg (K.add K.one K.one) := DetChain.neg_unique K _ _ hr
  apply Prod.ext
  · show K.add (K.add (K.mul (K.mul r h) (K.mul r h)) (K.mul (K.neg K.one) (K.mul (K.mul r h) (K.mul r h)))) K.zero = K.zero
    lib_ring
  · show K.add (K.add (K.mul (K.mul r h) (K.mul r h)) (K.mul (K.mul r h) (K.mul r h))) K.one = K.zero
    calc K.add (K.add (K.mul (K.mul r h) (K.mul r h)) (K.mul (K.mul r h) (K.mul r h))) K.one
        = K.add (K.mul (K.mul r r) (K.add (K.mul h h) (K.mul h h))) K.one := by lib_ring
      _ = K.add (K.mul (K.neg (K.add K.one K.one)) (K.add (K.mul h h) (K.mul h h))) K.one := by rw [hr']
      _ = K.add (K.neg (K.mul (K.add h h) (K.add h h))) K.one := by lib_ring
      _ = K.add (K.neg (K.mul K.one K.one)) K.one := by rw [hh]
      _ = K.zero := by lib_ring

/-- **the Frobenius at p = 8k + 3 sends s to −i·s** in K[i]. -/
theorem frob_s (r h : R) (hr : K.add (K.mul r r) (K.add K.one K.one) = K.zero) (hh : K.add h h = K.one) (k : Nat) :
    Frobenius.pw (Ki K) (K.mul r h, K.mul r h) (8 * k + 3) = (Ki K).neg ((Ki K).mul (K.zero, K.one) (K.mul r h, K.mul r h)) :=
  Frob8.frob3 (Ki K) (K.zero, K.one) (K.mul r h, K.mul r h) (i_sq K) (s_sq K r h hr hh) k

/-- **and i to −i**. -/
theorem frob_i (k : Nat) : Frobenius.pw (Ki K) (K.zero, K.one) (8 * k + 3) = (Ki K).neg (K.zero, K.one) :=
  Frob8.frobi3 (Ki K) (K.zero, K.one) (i_sq K) k

end Fp2S

#print axioms Fp2S.i_sq
#print axioms Fp2S.s_sq
#print axioms Fp2S.frob_s
#print axioms Fp2S.frob_i
