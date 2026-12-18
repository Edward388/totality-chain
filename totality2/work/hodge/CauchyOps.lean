/-
  hodge/CauchyOps.lean — HODGE goal HC-T3c0 (Cauchy tools for complex numbers): sums, negatives and products of
  complex Cauchy numbers (stmt/hodgef CauchyC) are Cauchy, by hodge/CauchyBr and the rational tools
  lib/CauchySeq.cauchy_add, cauchy_neg and lib/CauchyMul.cauchy_mul applied to real and imaginary parts.
    one_ne         1 is not 0 in Q
    cauchy_gadd    z, w Cauchy  gives  z + w Cauchy
    cauchy_gneg    z Cauchy  gives  -z Cauchy
    cauchy_gmul    z, w Cauchy  gives  z w Cauchy
  Lean 4 core plus hodge/CauchyBr, lib/CauchyMul. Proofs by hand.
-/
import hodge.CauchyBr
import lib.CauchyMul

namespace CauchyOps
open Open.HodgeF LibRat Open.RQ LibCauchy

theorem one_ne : ratR.one ≠ ratR.zero := fun h => Nat.noConfusion (Int.ofNat.inj (congrArg Q.num h))

/-- **Sums of complex Cauchy numbers are Cauchy.** -/
theorem cauchy_gadd (z w : CR) (hz : CauchyC z) (hw : CauchyC w) : CauchyC (fun n => gadd (z n) (w n)) :=
  CauchyBr.cauchy_of _
    (cauchy_add ratR ratPos ratOF (CauchyBr.cauchy_re z hz) (CauchyBr.cauchy_re w hw))
    (cauchy_add ratR ratPos ratOF (CauchyBr.cauchy_im z hz) (CauchyBr.cauchy_im w hw))

/-- **Negatives of complex Cauchy numbers are Cauchy.** -/
theorem cauchy_gneg (z : CR) (hz : CauchyC z) : CauchyC (fun n => gneg (z n)) :=
  CauchyBr.cauchy_of _
    (cauchy_neg ratR ratPos (CauchyBr.cauchy_re z hz))
    (cauchy_neg ratR ratPos (CauchyBr.cauchy_im z hz))

/-- **Products of complex Cauchy numbers are Cauchy.** -/
theorem cauchy_gmul (z w : CR) (hz : CauchyC z) (hw : CauchyC w) : CauchyC (fun n => gmul (z n) (w n)) :=
  CauchyBr.cauchy_of _
    (cauchy_add ratR ratPos ratOF
      (cauchy_mul ratR ratPos ratOF one_ne (CauchyBr.cauchy_re z hz) (CauchyBr.cauchy_re w hw))
      (cauchy_neg ratR ratPos
        (cauchy_mul ratR ratPos ratOF one_ne (CauchyBr.cauchy_im z hz) (CauchyBr.cauchy_im w hw))))
    (cauchy_add ratR ratPos ratOF
      (cauchy_mul ratR ratPos ratOF one_ne (CauchyBr.cauchy_re z hz) (CauchyBr.cauchy_im w hw))
      (cauchy_mul ratR ratPos ratOF one_ne (CauchyBr.cauchy_im z hz) (CauchyBr.cauchy_re w hw)))

end CauchyOps

#print axioms CauchyOps.one_ne
#print axioms CauchyOps.cauchy_gadd
#print axioms CauchyOps.cauchy_gneg
#print axioms CauchyOps.cauchy_gmul
