/-
  lang/OrbClassCnt — LGL Shimura step E11, the orbital count split by the type of the characteristic polynomial, for every
  prime p = 2 m + 3 (from lang/OrbCountGen.count_formula):
      split    (χ(t^2 − 4 d) = 1):   p (p + 1)      = |GL_2(F_p)| / (p − 1)^2   (split torus)            (count_split, orbit_split)
      nonsplit (χ(t^2 − 4 d) = −1):  p (p − 1)      = |GL_2(F_p)| / (p^2 − 1)   (nonsplit torus)         (count_nonsplit, orbit_nonsplit)
      repeated (t^2 = 4 d):          p^2 = 1 + (p^2 − 1), the scalar matrix and one regular class of
                                     size |GL_2(F_p)| / (p (p − 1))                                       (count_rep, orbit_rep)
  with |GL_2(F_p)| = (p^2 − 1)(p^2 − p). The orbit identities are the counts times the centraliser orders.
    count_split, count_nonsplit, count_rep, orbit_split, orbit_nonsplit, orbit_rep
  Lean 4 core plus lang/OrbCountGen; proofs by rewriting and lib_int, no axioms.
-/
import lang.OrbCountGen

namespace OrbClassCnt

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **split discriminant: p (p + 1) matrices.** -/
theorem count_split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) (h : chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) = 1) :
    OrbCountGen.mcount m t d = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) := by
  rw [OrbCountGen.count_formula m hpr t d, h]
  lib_int

/-- **nonsplit discriminant: p (p − 1) matrices.** -/
theorem count_nonsplit (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) (h : chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) = -1) :
    OrbCountGen.mcount m t d = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) := by
  rw [OrbCountGen.count_formula m hpr t d, h]
  lib_int

/-- **repeated root: p^2 = 1 + (p^2 − 1) matrices.** -/
theorem count_rep (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)) = (ring (2 * m + 1 + 1)).zero) :
    OrbCountGen.mcount m t d = 1 + (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) := by
  rw [OrbCountGen.count_formula m hpr t d, h, chi_zero m]
  lib_int

/-- **p (p + 1) · (p − 1)^2 = |GL_2(F_p)|.** -/
theorem orbit_split : ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * ((((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1)) = (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - ((2 * m + 1 + 1 + 1 : Nat) : Int)) := by
  lib_int

/-- **p (p − 1) · (p^2 − 1) = |GL_2(F_p)|.** -/
theorem orbit_nonsplit : ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) = (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - ((2 * m + 1 + 1 + 1 : Nat) : Int)) := by
  lib_int

/-- **(p^2 − 1) · p (p − 1) = |GL_2(F_p)|.** -/
theorem orbit_rep : (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1)) = (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) - ((2 * m + 1 + 1 + 1 : Nat) : Int)) := by
  lib_int

end OrbClassCnt

#print axioms OrbClassCnt.count_split
#print axioms OrbClassCnt.count_nonsplit
#print axioms OrbClassCnt.count_rep
#print axioms OrbClassCnt.orbit_split
#print axioms OrbClassCnt.orbit_nonsplit
#print axioms OrbClassCnt.orbit_rep
