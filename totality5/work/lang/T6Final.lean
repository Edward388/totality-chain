/-
  lang/T6Final — T43, cycle 389: G5 for the order-6 Tate family — 6 | #E(𝔽_p) for E: y² + (1 − t)xy − (t + t²)y = x³ − (t + t²)x²,
  t ≠ 0, −1, 9t + 1 ≠ 0 (discriminant t⁶(t + 1)³(9t + 1)), unconditional.
  Lean 4 core only, no axioms.
-/
import lang.T6Count
import lang.T6Big

namespace T6LF

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map G7Tate1 Pairs

variable (m : Nat)

theorem big6 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : Big6 m := ⟨step1x m hpr, step2x m hpr, step4x m hpr⟩

/-- **G5, order 6: 6 | #E(𝔽_p).** -/
theorem g6t (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt6 m a) (pL m) = 6 * k :=
  g6t_of m hpr (big6 m hpr) a ht0 htm hD

end T6LF

#print axioms T6LF.big6
#print axioms T6LF.g6t
