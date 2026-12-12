/-
  ym/R2a7Cell — T45, G56e-4b5 [T1] (R2a-7h): soundness of one two-level cell certificate.
  A cell certificate is a RingD identity
      (C + 1)·Φ  =  toE3(1, 1, X1, W1, X2, W2, 0, n1, n2, T)
  with a tensor T of nonnegative entries; if the four atoms X1, W1, X2, W2 are ≥ 0 at the assignment ρ,
  then Φ ≥ 0 at ρ.  (For a box ε ∈ [a, b], ι ∈ [c, d] with ε = x/u, ι = u/(L·x) the atoms are
  sw·x − l·u, (l + d + 1)·u − sw·x, s·u − k·L·x, (k + e + 1)·L·x − s·u.)
      cell2
  Lean 4 core only, no axioms.
-/
import ym.R2aPos
import ym.RingD
import ym.PolyMono2
import ym.B2Box

namespace R2a7Cell

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the left side (C + 1)·Φ -/
def lhs (C : Nat) (Φ : LibRing.E) : LibRing.E := .mul (.const (Int.ofNat (C + 1))) Φ

/-- the constant atom 1 -/
def oneE : LibRing.E := .const (Int.ofNat 1)

theorem one_nn (h1 : O.le K.zero K.one) (ρ : Nat → R) : O.le K.zero (LibRing.eval K ρ oneE) :=
  B2Box.cN_nn K O h1 1

theorem cell2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (ρ : Nat → R) (C n1 n2 : Nat)
    (Φ X1 W1 X2 W2 : LibRing.E) (T : List (List (List (Nat × Nat))))
    (hc : RingD.check (lhs C Φ) (RingD.toE3 oneE oneE X1 W1 X2 W2 0 n1 n2 T) = true)
    (hT : PolyMono2.nn3 T = true)
    (hX1 : O.le K.zero (LibRing.eval K ρ X1)) (hW1 : O.le K.zero (LibRing.eval K ρ W1))
    (hX2 : O.le K.zero (LibRing.eval K ρ X2)) (hW2 : O.le K.zero (LibRing.eval K ρ W2)) :
    O.le K.zero (LibRing.eval K ρ Φ) := by
  have e := RingD.sound K ρ _ _ hc
  rw [RingD.eval_toE3] at e
  have nn := PolyMono2.nest_nn K O h1 _ _ _ _ _ _ (one_nn K O h1 ρ) (one_nn K O h1 ρ) hX1 hW1 hX2 hW2 0 n1 n2 T hT
  rw [← e] at nn
  have nn2 : O.le K.zero (K.mul (cN K (C + 1)) (LibRing.eval K ρ Φ)) := nn
  exact B2Box.nn_cancel K O _ _ (R2aPos.cpos K O h1 h10 C) nn2

end R2a7Cell

#print axioms R2a7Cell.one_nn
#print axioms R2a7Cell.cell2
