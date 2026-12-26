/-
  lang/AssocSign — LGL Shimura step, piece E10 (route (3) to associativity in every position: two points of the curve
  with the same x). Over field data (lang/ChordGroup.FD), if (x, y_1) and (x, y_2) lie on the curve then
      y_1 = y_2  or  y_1 = −y_2                                                                       (sign_or)
  Associativity in every position thus reduces to x(R_1) = x(R_2) together with the exclusion of R_1 = −R_2 when
  y(R_1) ≠ 0.
    sign_or
  Lean 4 core plus lang/ChordGroup; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup

namespace AssocSign

open DetChain LibRing ChordThird ChordGroup

section
variable {R : Type} (K : CRing R)

/-- **same x on the curve: y_1 = ±y_2.** -/
theorem sign_or (F : FD K) (a2 a4 a6 x y1 y2 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x)
    (h2 : K.mul y2 y2 = gc K a2 a4 a6 x) : y1 = y2 ∨ y1 = K.neg y2 := by
  cases hy : F.isz (K.add y1 y2) with
  | false => exact Or.inl (y_eq K a2 a4 a6 x y1 y2 _ h1 h2 (F.hi _ hy))
  | true =>
    refine Or.inr ?_
    have k := F.hz _ hy
    have e : y1 = K.add (K.neg y2) (K.add y1 y2) := by lib_ring
    rw [e, k]
    lib_ring

end

end AssocSign

#print axioms AssocSign.sign_or
