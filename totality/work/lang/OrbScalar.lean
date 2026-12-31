/-
  lang/OrbScalar — LGL Shimura step E11: the scalar class in the repeated-root case, for every prime p = 2 m + 3.
  The scalar matrix with trace t is a·I with 2 a = t, and 2 a = t has exactly one solution (scalar_unique, a ↦ 2 a is a
  bijection, lang/Jacobsthal.reindex_mul); when t^2 = 4 d it has determinant d (scalar_det). So of the
  p^2 = 1 + (p^2 − 1) matrices with t^2 = 4 d (lang/OrbClassCnt.count_rep) one is scalar (orbit of size 1, centraliser
  GL_2) and the other p^2 − 1 form the regular unipotent-type class (reg_count).
    two_ne, scalar_unique, scalar_det, reg_count
  Lean 4 core plus lang/OrbClassCnt and lang/OrbCountSum; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.OrbClassCnt
import lang.OrbCountSum

namespace OrbScalar

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

theorem two_ne : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := GaussSplit.two_ne_zero (2 * m)

/-- **exactly one a with 2 a = t.** -/
theorem scalar_unique (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun a => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a) t) (L m) = 1 :=
  (Jacobsthal.reindex_mul m hpr ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (two_ne m) (fun y => delta LibInt.intR y t)).trans
    (CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR t)

/-- **if 2 a = t and t^2 = 4 d then a^2 = d: the scalar matrix a·I has trace t and determinant d.** -/
theorem scalar_det (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d a : Zp (2 * m + 1 + 1)) (ha : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a = t) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)) = (ring (2 * m + 1 + 1)).zero) :
    (ring (2 * m + 1 + 1)).mul a a = d := by
  have htt : (ring (2 * m + 1 + 1)).mul t t = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d := by
    have e : (ring (2 * m + 1 + 1)).mul t t = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d) := by lib_ring
    rw [e, hD]
    lib_ring
  have e1 : (ring (2 * m + 1 + 1)).mul a a = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul a a) := by
    rw [OrbCountSum.four_inv m hpr]
    lib_ring
  have e2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) ((ring (2 * m + 1 + 1)).mul a a)
      = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a)) := by lib_ring
  have e3 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) d := by lib_ring
  rw [e1, e2, ha, htt, e3, OrbCountSum.four_inv m hpr]
  lib_ring

/-- **the non-scalar matrices with t^2 = 4 d: p^2 − 1 of them.** -/
theorem reg_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)) = (ring (2 * m + 1 + 1)).zero) :
    OrbCountGen.mcount m t d - 1 = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1 := by
  rw [OrbClassCnt.count_rep m hpr t d h]
  lib_int

end OrbScalar

#print axioms OrbScalar.two_ne
#print axioms OrbScalar.scalar_unique
#print axioms OrbScalar.scalar_det
#print axioms OrbScalar.reg_count
