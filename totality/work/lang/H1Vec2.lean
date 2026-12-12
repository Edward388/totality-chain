/-
  lang/H1Vec2 — T51 / G4 (b1) at all n, (sw3) for the class (1, 0, 1): **the vectors of value 2 of N(x) + N(y)
  are (±1, ±1)** (four of them): N x + N y = 2 with no norm 2 (NormSmall.no_two) forces N x = N y = 1.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.H2NoOne

namespace H1Vec2

open Euc11 (en nrm)

theorem h1_vec2 (x y : Int × Int) (h : en x + en y = 2) :
    (x = (1, 0) ∨ x = (-1, 0)) ∧ (y = (1, 0) ∨ y = (-1, 0)) := by
  rw [← Euc11.nrm_cast x, ← Euc11.nrm_cast y] at h
  have h' : nrm x + nrm y = 2 := Int.ofNat.inj h
  rcases H2NoOne.nat_two (nrm x) (nrm y) h' with ⟨e1, _⟩ | ⟨e1, e2⟩ | ⟨_, e2⟩
  · exact (NormSmall.no_two x e1).elim
  · exact ⟨H1Vec.unit_of x e1, H1Vec.unit_of y e2⟩
  · exact (NormSmall.no_two y e2).elim

end H1Vec2

#print axioms H1Vec2.h1_vec2
