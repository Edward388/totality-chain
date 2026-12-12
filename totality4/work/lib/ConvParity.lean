/-
  lib/ConvParity.lean — T46 shared library: splitting a Cauchy product at an even index by parity
  (commutative ring).
    conv_parity             Σ_{i+j=2T+2} c_i h_j = Σ_{a+b=T+1} c_{2a} h_{2b} + Σ_{a+b=T} c_{2a+1} h_{2b+1}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvAnti

namespace LibConvParity
open DetChain LibRing LibConvAnti

variable {R : Type} (K : CRing R)

/-- **Parity split of a Cauchy product.** -/
theorem conv_parity (h : Nat → R) : ∀ T (c : Nat → R),
    conv K c h (2 * T + 2) = K.add (conv K (fun a => c (2 * a)) (fun b => h (2 * b)) (T + 1))
      (conv K (fun a => c (2 * a + 1)) (fun b => h (2 * b + 1)) T)
  | 0, c => by
    show K.add (K.mul (c 0) (h 2)) (K.add (K.mul (c 1) (h 1)) (K.mul (c 2) (h 0)))
      = K.add (K.add (K.mul (c 0) (h 2)) (K.mul (c 2) (h 0))) (K.mul (c 1) (h 1))
    lib_ring
  | T + 1, c => by
    have ih := conv_parity h T (fun i => c (i + 2))
    show K.add (K.mul (c 0) (h (2 * T + 4))) (K.add (K.mul (c 1) (h (2 * T + 3))) (conv K (fun i => c (i + 2)) h (2 * T + 2)))
      = K.add (K.add (K.mul (c 0) (h (2 * T + 4))) (conv K (fun a => c (2 * a + 2)) (fun b => h (2 * b)) (T + 1)))
          (K.add (K.mul (c 1) (h (2 * T + 3))) (conv K (fun a => c (2 * a + 3)) (fun b => h (2 * b + 1)) T))
    rw [ih]
    show K.add (K.mul (c 0) (h (2 * T + 4))) (K.add (K.mul (c 1) (h (2 * T + 3)))
        (K.add (conv K (fun a => c (2 * a + 2)) (fun b => h (2 * b)) (T + 1))
          (conv K (fun a => c (2 * a + 3)) (fun b => h (2 * b + 1)) T)))
      = _
    lib_ring

end LibConvParity

#print axioms LibConvParity.conv_parity
