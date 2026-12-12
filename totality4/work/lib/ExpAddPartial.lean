/-
  lib/ExpAddPartial.lean — T46 shared library: the exponential partial sums of x + y as sums of Cauchy products
  (ordered field, 1 ≠ 0).
    es_add_conv             Σ_{k<n} (x + y)^k/k! = Σ_{T<n} Σ_{i+j=T} x^i/i! · y^j/j!
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpBinom
import lib.SConvPoly

namespace LibExpAddPartial
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibConvAnti LibExpBinom LibSConvPoly

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **exp partial sums of x + y = partial sums of the Cauchy product.** -/
theorem es_add_conv (x y : R) : ∀ n,
    es K P F (K.add x y) n = fsum K (fun T => conv K (et K P F x) (et K P F y) T) n
  | 0 => rfl
  | n + 1 => by
    show K.add (es K P F (K.add x y) n) (et K P F (K.add x y) n)
      = K.add (fsum K (fun T => conv K (et K P F x) (et K P F y) T) n) (conv K (et K P F x) (et K P F y) n)
    rw [es_add_conv x y n, et_binom K P F h10 x y n]

end LibExpAddPartial

#print axioms LibExpAddPartial.es_add_conv
