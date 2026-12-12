/-
  hodge/SeedFam.lean — T41 cycle 1145 (goal G749a): the first members of the family F_p through the m = 70 seed.
  For an odd prime p ≠ 7, F_p ⊂ Z/14p is the coset {1 + 14k : k < p} with its element x ≡ 0 (mod p) replaced by
  x + 6p. Balanced exactly when p mod 14 ∈ {1, 3, 5} (computation, p ≤ 89); here, by rfl:
    f3    F_3 = [1, 29, 33] at m = 42:   balanced and indecomposable
    f5    F_5 = [1, 29, 43, 45, 57] at m = 70 (the open seed of G498c):   balanced and indecomposable
    f17b  F_17 at m = 238:   balanced
    f19b  F_19 at m = 266:   balanced
  (indecomposability of F_17, F_19: hodge/SeedFamK, Kamiak).

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Indecomp

namespace SeedFam
open Indecomp

set_option maxRecDepth 100000 in
theorem f3 : bal 42 [1, 29, 33] = true ∧ indec 42 [1, 29, 33] = true := ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem f5 : bal 70 [1, 29, 43, 45, 57] = true ∧ indec 70 [1, 29, 43, 45, 57] = true := ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem f17b : bal 238 [1, 15, 29, 43, 57, 71, 99, 113, 127, 141, 155, 169, 183, 187, 197, 211, 225] = true := rfl

set_option maxRecDepth 100000 in
theorem f19b : bal 266 [1, 15, 29, 43, 71, 85, 99, 113, 127, 141, 155, 169, 171, 183, 197, 211, 225, 239, 253] = true := rfl

end SeedFam

#print axioms SeedFam.f3
#print axioms SeedFam.f5
#print axioms SeedFam.f17b
#print axioms SeedFam.f19b
