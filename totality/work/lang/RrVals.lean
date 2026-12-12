/-
  lang/RrVals — T51 / G4 (b1) at all n, sw1b (iv): the abstract prime-power sequence R of lang/PPConv
  (R(0) = 1, R(i + 1) = 1 + x R(i)) takes the values of the ℤ[θ] counts (lang/RSplit11):
    x = 1:   R(i) = i + 1,      x = −1:  R(2k) = 1, R(2k + 1) = 0,      x = 0:  R(i) = 1.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.PPConv

namespace RrVals

open PPConv

theorem split : ∀ i : Nat, Rr 1 i = Int.ofNat (i + 1)
  | 0 => rfl
  | i + 1 => by
    show 1 + 1 * Rr 1 i = Int.ofNat (i + 1 + 1)
    rw [split i]
    show 1 + 1 * Int.ofNat (i + 1) = Int.ofNat (i + 1) + 1
    lib_int

theorem inert : ∀ k : Nat, Rr (-1) (2 * k) = 1 ∧ Rr (-1) (2 * k + 1) = 0
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have ih := inert k
    have e1 : Rr (-1) (2 * (k + 1)) = 1 + -1 * Rr (-1) (2 * k + 1) := rfl
    have e2 : Rr (-1) (2 * (k + 1) + 1) = 1 + -1 * Rr (-1) (2 * (k + 1)) := rfl
    have h1 : Rr (-1) (2 * (k + 1)) = 1 := by rw [e1, ih.2]; rfl
    exact ⟨h1, by rw [e2, h1]; rfl⟩

theorem ramified : ∀ i : Nat, Rr 0 i = 1
  | 0 => rfl
  | i + 1 => by
    show 1 + 0 * Rr 0 i = 1
    lib_int

end RrVals

#print axioms RrVals.split
#print axioms RrVals.inert
#print axioms RrVals.ramified
