/-
  T122. found/TwoLevel — two-level type theory as a point: an outer strict
  equality (Lean's Eq, with UIP — T99) and an inner path equality given by
  an interval parameter (T127 OP1).
  * Strict equality gives inner paths (ofEq), compatible with composition
    by Eq: the outer level controls the inner one.
  * Inner paths need not be strict: on the two-point interval a non-constant
    map gives a path between distinct points (the outer/inner split).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OrtonPitts

namespace Found

namespace TwoL

open OP

/-- outer equality ⇒ inner path -/
def outerToInner (J : Interval) {A : Type} {a b : A} (e : a = b) : Path J A a b := ofEq J e

/-- a path that is strictly constant comes from an outer equality -/
theorem innerConstToOuter (J : Interval) {A : Type} {a b : A} (q : Path J A a b)
    (h : ∀ i, q.p i = q.p J.i0) : a = b := eq_of_const J q h

/-- on the two-point interval, the identity map is an inner path between the distinct
  endpoints — inner paths are finer than outer equality -/
def nonstrict : Path two Two Two.o Two.l := ⟨fun i => i, rfl, rfl⟩

theorem nonstrict_distinct : (Two.o : Two) ≠ Two.l := fun e => Two.noConfusion e

end TwoL

end Found

#print axioms Found.TwoL.outerToInner
#print axioms Found.TwoL.innerConstToOuter
#print axioms Found.TwoL.nonstrict
#print axioms Found.TwoL.nonstrict_distinct
