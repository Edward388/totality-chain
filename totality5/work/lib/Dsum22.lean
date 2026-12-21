/-
  lib/Dsum22.lean — T46 shared library, cycle 529 (G199, G200): local factor coefficients of a 2+2 block.

  Any commutative ring:
    dsum_euler22   A, B 2×2: det(I − x(A⊕B)) = 1 − (t₁+t₂)x + (d₁+d₂+t₁t₂)x² − (t₁d₂+t₂d₁)x³ + d₁d₂x⁴   (convolution of coefficients)
    c2_block       M 4×4, lower-left 2×2 block 0 ⇒ c₂(M) = c₂(A) + tr A tr B + c₂(B)   (c₂ = sum of principal 2×2 minors, CharPoly34)
    det_block22    same M: det M = det A det B   (DetBlock)
  Lean 4 core only, no axioms.
-/
import lib.TriPow

namespace LibDsum22
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R)

/-- **Coefficients of L(A⊕B) = convolution of the coefficients of L(A), L(B).** -/
theorem dsum_euler22 (A B : Nat → Nat → R) (x : R) :
    det K (2 + 2) (imx K (dsum K A B 2) x)
      = K.add (K.add (K.add (K.add K.one (K.neg (K.mul (K.add (trace (toSemi K) 2 A) (trace (toSemi K) 2 B)) x)))
          (K.mul (K.add (K.add (det K 2 A) (det K 2 B)) (K.mul (trace (toSemi K) 2 A) (trace (toSemi K) 2 B))) (K.mul x x)))
          (K.neg (K.mul (K.add (K.mul (trace (toSemi K) 2 A) (det K 2 B)) (K.mul (trace (toSemi K) 2 B) (det K 2 A))) (K.mul (K.mul x x) x))))
          (K.mul (K.mul (det K 2 A) (det K 2 B)) (K.mul (K.mul x x) (K.mul x x))) := by
  rw [det_dsum_euler, LibGL2Inv.euler2, LibGL2Inv.euler2]
  generalize trace (toSemi K) 2 A = t1
  generalize trace (toSemi K) 2 B = t2
  generalize det K 2 A = d1
  generalize det K 2 B = d2
  lib_ring

variable (M : Nat → Nat → R) (h20 : M 2 0 = K.zero) (h21 : M 2 1 = K.zero) (h30 : M 3 0 = K.zero) (h31 : M 3 1 = K.zero)

include h20 h21 h30 h31 in
/-- **c₂(M) = c₂(A) + tr A tr B + c₂(B).** -/
theorem c2_block : (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1))))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2)))))
    = K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.mul (K.add (M 0 0) (M 1 1)) (K.add (M 2 2) (M 3 3)))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2)))) := by
  rw [h20, h21, h30, h31]; lib_ring

include h20 h21 h30 h31 in
/-- **det M = det A det B.** -/
theorem det_block22 : det K 4 M = K.mul (det K 2 M) (det K 2 (fun i j => M (2 + i) (2 + j))) :=
  LibDetBlock.det_block K 2 2 M (fun i j hi hi' hj => by
    rcases LibSym3Tri.four i hi' with rfl | rfl | rfl | rfl <;>
      rcases LibSym3Tri.four j (Nat.lt_trans hj (by decide)) with rfl | rfl | rfl | rfl <;>
      first | exact h20 | exact h21 | exact h30 | exact h31 | exact absurd hi (by decide) | exact absurd hj (by decide))

end LibDsum22

#print axioms LibDsum22.dsum_euler22
#print axioms LibDsum22.c2_block
#print axioms LibDsum22.det_block22
