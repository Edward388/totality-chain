/-
  lib/CsAddPartial.lean — T46 shared library: the cosine addition formula for the partial sums, with the
  Cauchy-product tails as remainder (ordered field, 1 ≠ 0; u, v = CsSnSqCoef.u, v).
    shift_sum               Σ_{T<m} u(x+y)_{T+1} = Σ_{T<m} Σ_{a+b=T+1} u x a u y b − Σ_{T<m} Σ_{a+b=T} v x a v y b
    cs_add_partial          cs(x+y)(m+1) + tr (u y)(u x)(m+1) = cs x (m+1) cs y (m+1) − sn x m sn y m + tr (v y)(v x) m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnAddCoef
import lib.RowsTail

namespace LibCsAddPartial
open DetChain LibRing LibCS LibConvAnti LibSConvPoly LibExpCauchy LibSinCosSeries LibRowsTail LibCsSnSqCoef
  LibCsAddCoef

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem shift_sum (x y : R) : ∀ m,
    fsum K (fun T => u K P F (K.add x y) (T + 1)) m
      = K.add (fsum K (fun T => conv K (u K P F x) (u K P F y) (T + 1)) m)
          (K.neg (fsum K (conv K (v K P F x) (v K P F y)) m))
  | 0 => by show K.zero = K.add K.zero (K.neg K.zero); lib_ring
  | m + 1 => by
    have ih := shift_sum x y m
    have c := cs_add_coef K P F h10 x y m
    show K.add (fsum K (fun T => u K P F (K.add x y) (T + 1)) m) (u K P F (K.add x y) (m + 1))
      = K.add (K.add (fsum K (fun T => conv K (u K P F x) (u K P F y) (T + 1)) m) (conv K (u K P F x) (u K P F y) (m + 1)))
          (K.neg (K.add (fsum K (conv K (v K P F x) (v K P F y)) m) (conv K (v K P F x) (v K P F y) m)))
    lib_lc K [ih, c] [K.one, K.one]

include h10 in
/-- **Cosine addition formula for the partial sums.** -/
theorem cs_add_partial (x y : R) (m : Nat) :
    K.add (cs K P F (K.add x y) (m + 1)) (tr K (u K P F y) (u K P F x) (m + 1))
      = K.add (K.add (K.mul (cs K P F x (m + 1)) (cs K P F y (m + 1))) (K.neg (K.mul (sn K P F x m) (sn K P F y m))))
          (tr K (v K P F y) (v K P F x) m) := by
  have f1 := fsum_front K (u K P F (K.add x y)) m
  have s := shift_sum K P F h10 x y m
  have a := prod_conv_tr K (u K P F x) (u K P F y) (m + 1)
  have fa := fsum_front K (conv K (u K P F x) (u K P F y)) m
  have b := prod_conv_tr K (v K P F x) (v K P F y) m
  have c0 := cs_add_coef0 K P F x y
  rw [fa] at a
  show K.add (fsum K (u K P F (K.add x y)) (m + 1)) (tr K (u K P F y) (u K P F x) (m + 1))
      = K.add (K.add (K.mul (fsum K (u K P F x) (m + 1)) (fsum K (u K P F y) (m + 1)))
          (K.neg (K.mul (fsum K (v K P F x) m) (fsum K (v K P F y) m)))) (tr K (v K P F y) (v K P F x) m)
  rw [f1, a, b]
  lib_lc K [s, c0] [K.one, K.one]

end LibCsAddPartial

#print axioms LibCsAddPartial.shift_sum
#print axioms LibCsAddPartial.cs_add_partial
