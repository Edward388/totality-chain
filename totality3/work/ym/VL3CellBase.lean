/-
  ym/VL3CellBase — T45, e8b-I middle s: the cell version of VL3Nn.leaf / VL3Nn.cells.  The first atom pair
  (X1 : W1) = (31 : A) ranges over a cell l ≤ X1/W1 ≤ l + 1 (i.e. l·A ≤ 31 ≤ (l+1)·A, covering 2 ≤ a ≤ 30 with
  l = 1..15), the other two over the unit cell as before.  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.VL3Nn

namespace VL3CellBase

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

/-- a leaf on the cell l ≤ X1/W1 ≤ l + 1 (second and third pairs on the unit cell), and a passing check -/
theorem leafC (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X1 W1 X2 W2 X3 W3 : R) (l n1 n2 n3 : Nat)
    (a0 : O.le (K.mul (cN K l) W1) X1) (a1 : O.le X1 (K.mul (cN K (l + (0 + 1))) W1))
    (b0 : O.le (K.mul (cN K 0) W2) X2) (b1 : O.le X2 (K.mul (cN K (0 + 1)) W2))
    (c0 : O.le (K.mul (cN K 0) W3) X3) (c1 : O.le X3 (K.mul (cN K (0 + 1)) W3))
    (T : List (List (List (Nat × Nat)))) (hc : PolyBox.check l (0 + 1) n1 0 (0 + 1) n2 0 (0 + 1) n3 T = true) :
    O.le K.zero (PolyBox.evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) := by
  have hb := PolyBox.box3_nn K O h1 _ _ _ _ _ _ _ _ _ _ _ _ l (0 + 1) n1 0 (0 + 1) n2 0 (0 + 1) n3
    (B2Box.hX_gen K X1 W1 l) (B2Box.hAB_gen K X1 W1 l (0 + 1))
    (B2Box.hX_gen K X2 W2 0) (B2Box.hAB_gen K X2 W2 0 (0 + 1))
    (B2Box.hX_gen K X3 W3 0) (B2Box.hAB_gen K X3 W3 0 (0 + 1))
    (B2Box.sub_nn K O _ _ a0) (B2Box.sub_nn K O _ _ a1) (B2Box.sub_nn K O _ _ b0) (B2Box.sub_nn K O _ _ b1)
    (B2Box.sub_nn K O _ _ c0) (B2Box.sub_nn K O _ _ c1) T hc
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) n1)
    (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) n2)) (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) n3)
  exact B2Box.nn_cancel K O _ _ hP hb

/-- the region of e8b-I on the s-cell l: l·A ≤ 31 ≤ (l+1)·A, u = A·x ≤ 9/50, t = X·x ≤ 1/4 -/
structure RegC (l : Nat) (A X x : R) : Prop where
  hA0 : O.le K.zero A
  hl0 : O.le (K.mul (cN K l) A) (cN K 31)
  hl1 : O.le (cN K 31) (K.mul (cN K (l + (0 + 1))) A)
  hx : O.le K.zero x
  hX : O.le K.zero X
  hu : O.le (K.mul (cN K 50) (K.mul A x)) (cN K 9)
  ht : O.le (K.mul (cN K 4) (K.mul X x)) K.one

theorem cellsC (h1 : O.le K.zero K.one) (l : Nat) (A X x : R) (G : RegC K O l A X x) :
    (O.le (K.mul (cN K l) A) (cN K 31) ∧ O.le (cN K 31) (K.mul (cN K (l + (0 + 1))) A)) ∧
    (O.le (K.mul (cN K 0) (cN K 9)) (K.mul (cN K 50) (K.mul A x)) ∧
      O.le (K.mul (cN K 50) (K.mul A x)) (K.mul (cN K (0 + 1)) (cN K 9))) ∧
    (O.le (K.mul (cN K 0) K.one) (K.mul (cN K 4) (K.mul X x)) ∧
      O.le (K.mul (cN K 4) (K.mul X x)) (K.mul (cN K (0 + 1)) K.one)) := by
  refine ⟨⟨G.hl0, G.hl1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [VL3Nn.m0]; exact O.mul_nonneg _ _ (B2Box.cN_nn K O h1 50) (O.mul_nonneg _ _ G.hA0 G.hx)
  · rw [VL3Nn.m1]; exact G.hu
  · rw [VL3Nn.m0]; exact O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (O.mul_nonneg _ _ G.hX G.hx)
  · rw [VL3Nn.m1]; exact G.ht

end VL3CellBase

#print axioms VL3CellBase.leafC
#print axioms VL3CellBase.cellsC
