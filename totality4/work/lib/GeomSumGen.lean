/-
  lib/GeomSumGen.lean — T46 shared library: the finite geometric sum for any ratio (commutative ring).
    geom_sum_mul            (Σ_{k<n} h^k) (1 − h) = 1 − h^n
    geom_sum_eq             h ≠ 1 in a field: Σ_{k<n} h^k = (1 − h^n) / (1 − h)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvPoly
import lib.GeomCauchy

namespace LibGeomSumGen
open DetChain LibRing LibCS LibGron LibCauchy LibSConvPoly

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem geom_sum_mul (h : R) : ∀ n,
    K.mul (fsum K (LibGeomCauchy.pw K h) n) (sub K K.one h) = sub K K.one (LibGeomCauchy.pw K h n)
  | 0 => by show K.mul K.zero (sub K K.one h) = sub K K.one K.one; unfold sub; lib_ring
  | n + 1 => by
    have ih := geom_sum_mul h n
    show K.mul (K.add (fsum K (LibGeomCauchy.pw K h) n) (LibGeomCauchy.pw K h n)) (sub K K.one h)
      = sub K K.one (K.mul (LibGeomCauchy.pw K h n) h)
    unfold sub at ih ⊢
    lib_lc K [ih] [K.one]

/-- **Finite geometric sum.** -/
theorem geom_sum_eq (h : R) (h1 : sub K K.one h ≠ K.zero) (n : Nat) :
    fsum K (LibGeomCauchy.pw K h) n = K.mul (sub K K.one (LibGeomCauchy.pw K h n)) (F.inv (sub K K.one h)) := by
  have mi := F.mul_inv _ h1
  have g := geom_sum_mul K h n
  rw [← g]
  lib_lc K [mi] [K.neg (fsum K (LibGeomCauchy.pw K h) n)]

end LibGeomSumGen

#print axioms LibGeomSumGen.geom_sum_mul
#print axioms LibGeomSumGen.geom_sum_eq
