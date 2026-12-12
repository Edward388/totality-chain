/-
  lib/CsAddCoef.lean — T46 shared library: the cosine addition formula coefficientwise (ordered field, 1 ≠ 0).
  u x k = (−1)^k x^{2k}/(2k)!, v x k = (−1)^k x^{2k+1}/(2k+1)! (CsSnSqCoef.u, v).
    conv_sgn2               Σ_{a+b=n} ((−1)^a f_a)((−1)^b g_b) = (−1)^n Σ_{a+b=n} f_a g_b
    cs_add_coef0            u (x+y) 0 = Σ_{a+b=0} u x a · u y b
    cs_add_coef             u (x+y) (T+1) = Σ_{a+b=T+1} u x a · u y b − Σ_{a+b=T} v x a · v y b
  (Exponential binomial theorem ExpBinom.et_binom at the even index 2T + 2, split by parity.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnSqCoef
import lib.ExpBinom

namespace LibCsAddCoef
open DetChain LibRing LibCS LibConvAnti LibExpCauchy LibExpBinom LibLeibnizTest LibConvParity LibCsSnSqCoef

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem conv_sgn2 (f g : Nat → R) (n : Nat) :
    conv K (fun a => K.mul (sgn K a) (f a)) (fun b => K.mul (sgn K b) (g b)) n = K.mul (sgn K n) (conv K f g n) := by
  have e := conv_sgn K g n f K.one
  rw [show K.mul K.one (sgn K n) = sgn K n by lib_ring] at e
  rw [← e]
  exact conv_congr K n (fun i => by show K.mul (sgn K i) (f i) = K.mul (K.mul K.one (sgn K i)) (f i); lib_ring) (fun _ => rfl)

theorem cs_add_coef0 (x y : R) : u K P F (K.add x y) 0 = conv K (u K P F x) (u K P F y) 0 := by
  show K.mul K.one K.one = K.mul (K.mul K.one K.one) (K.mul K.one K.one); lib_ring

include h10 in
/-- **Cosine addition formula, coefficientwise.** -/
theorem cs_add_coef (x y : R) (T : Nat) :
    u K P F (K.add x y) (T + 1)
      = K.add (conv K (u K P F x) (u K P F y) (T + 1)) (K.neg (conv K (v K P F x) (v K P F y) T)) := by
  have b := et_binom K P F h10 x y (2 * T + 2)
  rw [conv_parity K (et K P F y) T (et K P F x)] at b
  have cu := conv_sgn2 K (fun a => et K P F x (2 * a)) (fun b => et K P F y (2 * b)) (T + 1)
  have cv := conv_sgn2 K (fun a => et K P F x (2 * a + 1)) (fun b => et K P F y (2 * b + 1)) T
  show K.mul (K.neg (sgn K T)) (et K P F (K.add x y) (2 * T + 2)) = _
  rw [b]
  show _ = K.add (conv K (fun a => K.mul (sgn K a) (et K P F x (2 * a))) (fun b => K.mul (sgn K b) (et K P F y (2 * b))) (T + 1))
    (K.neg (conv K (fun a => K.mul (sgn K a) (et K P F x (2 * a + 1))) (fun b => K.mul (sgn K b) (et K P F y (2 * b + 1))) T))
  rw [cu, cv]
  show _ = K.add (K.mul (K.neg (sgn K T)) _) _
  lib_ring

end LibCsAddCoef

#print axioms LibCsAddCoef.conv_sgn2
#print axioms LibCsAddCoef.cs_add_coef0
#print axioms LibCsAddCoef.cs_add_coef
