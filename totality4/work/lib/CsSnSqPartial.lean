/-
  lib/CsSnSqPartial.lean — T46 shared library: the cosine and sine partial sums satisfy cos² + sin² = 1
  up to an explicit remainder (ordered field, 1 ≠ 0).  u, v = CsSnSqCoef.u, v (cosine and sine terms).
    pair_sum_zero           Σ_{T<m} (Σ_{i+j=T+1} u_i u_j + Σ_{i+j=T} v_i v_j) = 0
    cs_sn_sq_partial        cs x (m+1)² + sn x (m+1)² = 1 + Σ_{i+j=m} v_i v_j + tr u u (m+1) + tr v v (m+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnSqCoef
import lib.RowsTail

namespace LibCsSnSqPartial
open DetChain LibRing LibCS LibConvAnti LibSConvPoly LibExpCauchy LibSinCosSeries LibRowsTail LibCsSnSqCoef

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem pair_sum_zero (x : R) : ∀ m,
    K.add (fsum K (fun T => conv K (u K P F x) (u K P F x) (T + 1)) m) (fsum K (conv K (v K P F x) (v K P F x)) m) = K.zero
  | 0 => by show K.add K.zero K.zero = K.zero; lib_ring
  | m + 1 => by
    have ih := pair_sum_zero x m
    have c := cs_sn_sq_coef K P F h10 x m
    show K.add (K.add (fsum K (fun T => conv K (u K P F x) (u K P F x) (T + 1)) m) (conv K (u K P F x) (u K P F x) (m + 1)))
      (K.add (fsum K (conv K (v K P F x) (v K P F x)) m) (conv K (v K P F x) (v K P F x) m)) = K.zero
    lib_lc K [ih, c] [K.one, K.one]

include h10 in
/-- **cos² + sin² = 1 for the partial sums, with remainder.** -/
theorem cs_sn_sq_partial (x : R) (m : Nat) :
    K.add (K.mul (cs K P F x (m + 1)) (cs K P F x (m + 1))) (K.mul (sn K P F x (m + 1)) (sn K P F x (m + 1)))
      = K.add (K.add K.one (conv K (v K P F x) (v K P F x) m))
          (K.add (tr K (u K P F x) (u K P F x) (m + 1)) (tr K (v K P F x) (v K P F x) (m + 1))) := by
  have a := prod_conv_tr K (u K P F x) (u K P F x) (m + 1)
  have b := prod_conv_tr K (v K P F x) (v K P F x) (m + 1)
  have fa := fsum_front K (conv K (u K P F x) (u K P F x)) m
  have z := pair_sum_zero K P F h10 x m
  have c0 := cs_sq_zero K P F x
  rw [fa] at a
  show K.add (K.mul (fsum K (u K P F x) (m + 1)) (fsum K (u K P F x) (m + 1)))
      (K.mul (fsum K (v K P F x) (m + 1)) (fsum K (v K P F x) (m + 1))) = _
  rw [a, b]
  show K.add (K.add (K.add (conv K (u K P F x) (u K P F x) 0) (fsum K (fun T => conv K (u K P F x) (u K P F x) (T + 1)) m))
      (tr K (u K P F x) (u K P F x) (m + 1)))
    (K.add (K.add (fsum K (conv K (v K P F x) (v K P F x)) m) (conv K (v K P F x) (v K P F x) m))
      (tr K (v K P F x) (v K P F x) (m + 1))) = _
  lib_lc K [z, c0] [K.one, K.one]

end LibCsSnSqPartial

#print axioms LibCsSnSqPartial.pair_sum_zero
#print axioms LibCsSnSqPartial.cs_sn_sq_partial
