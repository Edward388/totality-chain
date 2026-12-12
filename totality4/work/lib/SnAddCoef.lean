/-
  lib/SnAddCoef.lean — T46 shared library: the odd-index parity split of a Cauchy product and the sine
  addition formula coefficientwise (ordered field, 1 ≠ 0; u, v = CsSnSqCoef.u, v).
    conv_parity_odd         Σ_{i+j=2T+1} c_i h_j = Σ_{a+b=T} c_{2a} h_{2b+1} + Σ_{a+b=T} c_{2a+1} h_{2b}
    sn_add_coef             v (x+y) T = Σ_{a+b=T} u x a · v y b + Σ_{a+b=T} v x a · u y b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsAddCoef

namespace LibSnAddCoef
open DetChain LibRing LibCS LibConvAnti LibExpCauchy LibExpBinom LibLeibnizTest LibCsSnSqCoef LibCsAddCoef

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- **Parity split of a Cauchy product at an odd index.** -/
theorem conv_parity_odd (h : Nat → R) : ∀ T (c : Nat → R),
    conv K c h (2 * T + 1) = K.add (conv K (fun a => c (2 * a)) (fun b => h (2 * b + 1)) T)
      (conv K (fun a => c (2 * a + 1)) (fun b => h (2 * b)) T)
  | 0, c => by
    show K.add (K.mul (c 0) (h 1)) (K.mul (c 1) (h 0)) = K.add (K.mul (c 0) (h 1)) (K.mul (c 1) (h 0))
    rfl
  | T + 1, c => by
    have ih := conv_parity_odd h T (fun i => c (i + 2))
    show K.add (K.mul (c 0) (h (2 * T + 3))) (K.add (K.mul (c 1) (h (2 * T + 2))) (conv K (fun i => c (i + 2)) h (2 * T + 1)))
      = K.add (K.add (K.mul (c 0) (h (2 * T + 3))) (conv K (fun a => c (2 * a + 2)) (fun b => h (2 * b + 1)) T))
          (K.add (K.mul (c 1) (h (2 * T + 2))) (conv K (fun a => c (2 * a + 3)) (fun b => h (2 * b)) T))
    rw [ih]
    show K.add (K.mul (c 0) (h (2 * T + 3))) (K.add (K.mul (c 1) (h (2 * T + 2)))
        (K.add (conv K (fun a => c (2 * a + 2)) (fun b => h (2 * b + 1)) T)
          (conv K (fun a => c (2 * a + 3)) (fun b => h (2 * b)) T)))
      = _
    lib_ring

include h10 in
/-- **Sine addition formula, coefficientwise.** -/
theorem sn_add_coef (x y : R) (T : Nat) :
    v K P F (K.add x y) T = K.add (conv K (u K P F x) (v K P F y) T) (conv K (v K P F x) (u K P F y) T) := by
  have b := et_binom K P F h10 x y (2 * T + 1)
  rw [conv_parity_odd K (et K P F y) T (et K P F x)] at b
  have c1 := conv_sgn2 K (fun a => et K P F x (2 * a)) (fun b => et K P F y (2 * b + 1)) T
  have c2 := conv_sgn2 K (fun a => et K P F x (2 * a + 1)) (fun b => et K P F y (2 * b)) T
  show K.mul (sgn K T) (et K P F (K.add x y) (2 * T + 1)) = _
  rw [b]
  show _ = K.add (conv K (fun a => K.mul (sgn K a) (et K P F x (2 * a))) (fun b => K.mul (sgn K b) (et K P F y (2 * b + 1))) T)
    (conv K (fun a => K.mul (sgn K a) (et K P F x (2 * a + 1))) (fun b => K.mul (sgn K b) (et K P F y (2 * b))) T)
  rw [c1, c2]; lib_ring

end LibSnAddCoef

#print axioms LibSnAddCoef.conv_parity_odd
#print axioms LibSnAddCoef.sn_add_coef
