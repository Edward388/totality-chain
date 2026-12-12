/-
  hodge/TriangNil.lean — T41 goal HC-T1 (existence of a C¹ triangulation, stmt/hodgef/Triang), first pieces.
  The coefficients of the equations are complex numbers given as Cauchy sequences, so "X(ℂ) is empty" is not
  decidable: a triangulation T of X decides it (T.K = [] exactly when X(ℂ) is empty, by the onto clause), so an
  existence theorem ∃ T for every X would decide lim c = 0 for every Cauchy c (take X = {c = 0} ⊂ ℙ⁰). The existence
  cell is therefore stated in the double-negation form TriangNN, which is what non-vacuity of HodgeConjR needs.
    nilT, triang_nil   the empty complex triangulates an empty X
    nil_empty          a triangulation with no simplex forces X(ℂ) empty
    nn_of_empty        TriangNN holds at every X with no point
  Lean 4 core plus stmt/hodgef/Triang.
-/
import stmt.hodgef.Triang

namespace TriangNil
open Open.HodgeF LibRat Open.RQ

/-- The existence cell in double-negation form. -/
def TriangNN : Prop :=
  ∀ N n eqs, SmoothProj N n eqs → ¬ ¬ ∃ T : Triang, IsTriang N eqs T

/-- The empty triangulation. -/
def nilT : Triang := ⟨[], 0, fun _ => ⟨0, fun _ => [], fun _ _ => []⟩⟩

/-- **The empty complex triangulates an empty X.** -/
theorem triang_nil (N : Nat) (eqs : List CPoly) (h : ∀ z, ¬ PtX N eqs z) : IsTriang N eqs nilT := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; exact nomatch (hs : s ∈ ([] : List Simp))
  · intro s hs; exact nomatch (hs : s ∈ ([] : List Simp))
  · intro s hs; exact nomatch (hs : s ∈ ([] : List Simp))
  · intro s hs; exact nomatch (hs : s ∈ ([] : List Simp))
  · intro s hs; exact nomatch (hs : s ∈ ([] : List Simp))
  · intro z hz _ _; exact (h z hz).elim
  · intro e he
    exact ⟨e, he, fun s _ _ _ hs => nomatch (hs : s ∈ ([] : List Simp))⟩

/-- **A triangulation with no simplex forces X(ℂ) empty.** -/
theorem nil_empty (N : Nat) (eqs : List CPoly) (T : Triang) (hT : IsTriang N eqs T) (hK : T.K = [])
    (e : Q) (he : PosQ e) (z : List CR) : ¬ PtX N eqs z := fun hz => by
  obtain ⟨s, _, hs, _⟩ := hT.2.2.2.2.1 z hz e he
  rw [hK] at hs
  exact nomatch hs

/-- TriangNN at an X with no point. -/
theorem nn_of_empty (N : Nat) (eqs : List CPoly) (h : ∀ z, ¬ PtX N eqs z) :
    ¬ ¬ ∃ T : Triang, IsTriang N eqs T :=
  fun k => k ⟨nilT, triang_nil N eqs h⟩

end TriangNil

#print axioms TriangNil.triang_nil
#print axioms TriangNil.nil_empty
#print axioms TriangNil.nn_of_empty
