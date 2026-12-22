/-
  lang/T21Bridge — T21 attack plan, first cell: the statement split by level. T21At d π is the rank statement of
  lang/BianchiCusp.T21 at one prime π of O_d (the relation matrix loses rank only along the cuspidal and eD d Eisenstein
  directions); T21 is exactly T21At at every admissible (d, π) (t21_of_at, at_of_t21), and the two evaluated levels of
  BianchiCusp give T21At there (at_5, at_7). The bridge from the Smith-form certificates of lang/BianchiK* to T21At at
  a certified level, and a uniform argument for all π (LANGLANDS_MAP T21-a, T21-c), are the next cells.
    T21At, t21_of_at, at_of_t21, at_5, at_7
  Lean 4 core plus lang/BianchiCusp; proofs by hand, no axioms.
-/
import lang.BianchiCusp

namespace T21Bridge

open BianchiRS BianchiCusp

/-- the T21 rank statement at one level (d, π). -/
def T21At (d : Nat) (pi : O) : Prop := rankQ (relMat d pi ++ parRows d pi) = rankQ (relMat d pi) + eD d

/-- **T21 from every level.** -/
theorem t21_of_at (h : ∀ (d : Nat) (pi : O), (d = 1 ∨ d = 2 ∨ d = 7 ∨ d = 11) → primeN (norm d pi).toNat = true → T21At d pi) :
    T21 := h

/-- **every level from T21.** -/
theorem at_of_t21 (h : T21) (d : Nat) (pi : O) (hd : d = 1 ∨ d = 2 ∨ d = 7 ∨ d = 11) (hp : primeN (norm d pi).toNat = true) :
    T21At d pi := h d pi hd hp

theorem at_5 : T21At 1 (2, 1) := t21_5

theorem at_7 : T21At 7 (0, 1) := t21_7

end T21Bridge

#print axioms T21Bridge.T21At
#print axioms T21Bridge.t21_of_at
#print axioms T21Bridge.at_of_t21
#print axioms T21Bridge.at_5
#print axioms T21Bridge.at_7
