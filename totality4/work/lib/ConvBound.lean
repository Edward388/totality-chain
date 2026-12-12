/-
  lib/ConvBound.lean — T46 shared library: termwise bounds for the Cauchy product (ordered field, 1 ≠ 0).
    conv_bound              |a_i| ≤ A_i, |b_j| ≤ B_j ⇒ |Σ_{i+j=T} a_i b_j| ≤ Σ_{i+j=T} A_i B_j   (ConvAnti.conv)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvAnti
import lib.CauchyMul

namespace LibConvBound
open DetChain LibRing LibCS LibGron LibCauchy LibConvAnti

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
/-- **Bound for the Cauchy product.** -/
theorem conv_bound : ∀ T (a b A B : Nat → R), (∀ i, Close K P (A i) (a i) K.zero) → (∀ j, Close K P (B j) (b j) K.zero) →
    Close K P (conv K A B T) (conv K a b T) K.zero
  | 0, a, b, A, B, ha, hb => by
    show Close K P (K.mul (A 0) (B 0)) (K.mul (a 0) (b 0)) K.zero
    exact close_mul K P F h10 (ha 0) (hb 0)
  | T + 1, a, b, A, B, ha, hb => by
    show Close K P (K.add (K.mul (A 0) (B (T + 1))) (conv K (fun i => A (i + 1)) B T))
      (K.add (K.mul (a 0) (b (T + 1))) (conv K (fun i => a (i + 1)) b T)) K.zero
    have c := close_add K P (close_mul K P F h10 (ha 0) (hb (T + 1)))
      (conv_bound T (fun i => a (i + 1)) b (fun i => A (i + 1)) B (fun i => ha (i + 1)) hb)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at c
    exact c

end LibConvBound

#print axioms LibConvBound.conv_bound
