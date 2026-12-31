/-
  lang/OrbStab — LGL Shimura step E11 (the orbit–stabiliser count for regular classes in GL_2(F_p)). With χ = χ(t^2 − 4 d)
  of a regular class (χ = ±1, so χ^2 = 1):
      |centraliser| · |class| = (p − 1)(p − χ) · p (p + χ) = (p^2 − 1)(p^2 − p) = |GL_2(F_p)|        (orbit_stab)
  combining the unit count (p − 1)(p − χ) of the centraliser F_p[C] (lang/OrbNormCnt.zero_count) with the class size
  p^2 + p χ (lang/OrbCountGen): the classes of regular elements are exactly the orbits of GL_2(F_p) acting by conjugation.
  For the scalar class (lang/OrbScalar) the centraliser is all of GL_2 and the class has one element:
      |GL_2(F_p)| · 1 = |GL_2(F_p)|                                                                (orbit_scalar)
    units, orbit_stab, orbit_scalar
  Lean 4 core; proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace OrbStab

/-- **the unit count from the zero count: p^2 − 1 − (p − 1)(1 + χ) = (p − 1)(p − χ).** -/
theorem units (p c : Int) : p * p - (1 + (p - 1) * (1 + c)) = (p - 1) * (p - c) := by
  lib_int

/-- **(p − 1)(p − χ) · p (p + χ) = (p^2 − 1)(p^2 − p) when χ^2 = 1.** -/
theorem orbit_stab (p c : Int) (hc : c * c = 1) :
    ((p - 1) * (p - c)) * (p * p + p * c) = (p * p - 1) * (p * p - p) := by
  have e : ((p - 1) * (p - c)) * (p * p + p * c) = (p * p - p) * (p * p - c * c) := by lib_int
  rw [e, hc]
  lib_int

/-- **the scalar class: |GL_2| · 1 = |GL_2|.** -/
theorem orbit_scalar (p : Int) : ((p * p - 1) * (p * p - p)) * 1 = (p * p - 1) * (p * p - p) := by
  lib_int

end OrbStab

#print axioms OrbStab.units
#print axioms OrbStab.orbit_stab
#print axioms OrbStab.orbit_scalar
