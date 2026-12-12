/-
  ym/VL3Nn — T45, e8b-L3: the four Bernstein tensors of VL3Data are nonnegative on the region
      A ≥ 31  (s = 1/A ≤ 1/31),   50·A·x ≤ 9  (u = A·x ≤ 0.18),   4·X·x ≤ 1  (t = X·x ≤ 1/4),
  i.e. 0 ≤ evNest (31 : A) (50·A·x : 9) (4·X·x : 1) T_k, from the kernel checks VL3Chk.ck_k (PolyBox.box3_nn on
  the unit cells l = 0, d = 1).  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.VL3Chk

namespace VL3Nn

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

/-- a unit-cell leaf: 0·W_i ≤ X_i ≤ 1·W_i for the three atom pairs, and a passing check -/
theorem leaf (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X1 W1 X2 W2 X3 W3 : R) (n1 n2 n3 : Nat)
    (a0 : O.le (K.mul (cN K 0) W1) X1) (a1 : O.le X1 (K.mul (cN K (0 + 1)) W1))
    (b0 : O.le (K.mul (cN K 0) W2) X2) (b1 : O.le X2 (K.mul (cN K (0 + 1)) W2))
    (c0 : O.le (K.mul (cN K 0) W3) X3) (c1 : O.le X3 (K.mul (cN K (0 + 1)) W3))
    (T : List (List (List (Nat × Nat)))) (hc : PolyBox.check 0 (0 + 1) n1 0 (0 + 1) n2 0 (0 + 1) n3 T = true) :
    O.le K.zero (PolyBox.evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) := by
  have hb := PolyBox.box3_nn K O h1 _ _ _ _ _ _ _ _ _ _ _ _ 0 (0 + 1) n1 0 (0 + 1) n2 0 (0 + 1) n3
    (B2Box.hX_gen K X1 W1 0) (B2Box.hAB_gen K X1 W1 0 (0 + 1))
    (B2Box.hX_gen K X2 W2 0) (B2Box.hAB_gen K X2 W2 0 (0 + 1))
    (B2Box.hX_gen K X3 W3 0) (B2Box.hAB_gen K X3 W3 0 (0 + 1))
    (B2Box.sub_nn K O _ _ a0) (B2Box.sub_nn K O _ _ a1) (B2Box.sub_nn K O _ _ b0) (B2Box.sub_nn K O _ _ b1)
    (B2Box.sub_nn K O _ _ c0) (B2Box.sub_nn K O _ _ c1) T hc
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) n1)
    (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) n2)) (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) n3)
  exact B2Box.nn_cancel K O _ _ hP hb

/-- the region of e8b-I in atoms -/
structure Reg (A X x : R) : Prop where
  hA : O.le (cN K 31) A
  hx : O.le K.zero x
  hX : O.le K.zero X
  hu : O.le (K.mul (cN K 50) (K.mul A x)) (cN K 9)
  ht : O.le (K.mul (cN K 4) (K.mul X x)) K.one

theorem m0 (W : R) : K.mul (cN K 0) W = K.zero := by
  show K.mul K.zero W = K.zero; generalize W = w; lib_ring

theorem m1 (W : R) : K.mul (cN K (0 + 1)) W = W := by
  show K.mul (K.add K.one K.zero) W = W; generalize W = w; lib_ring

theorem cells (h1 : O.le K.zero K.one) (A X x : R) (G : Reg K O A X x) :
    (O.le (K.mul (cN K 0) A) (cN K 31) ∧ O.le (cN K 31) (K.mul (cN K (0 + 1)) A)) ∧
    (O.le (K.mul (cN K 0) (cN K 9)) (K.mul (cN K 50) (K.mul A x)) ∧
      O.le (K.mul (cN K 50) (K.mul A x)) (K.mul (cN K (0 + 1)) (cN K 9))) ∧
    (O.le (K.mul (cN K 0) K.one) (K.mul (cN K 4) (K.mul X x)) ∧
      O.le (K.mul (cN K 4) (K.mul X x)) (K.mul (cN K (0 + 1)) K.one)) := by
  have hA0 : O.le K.zero A := O.le_trans _ _ _ (B2Box.cN_nn K O h1 31) G.hA
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [m0]; exact B2Box.cN_nn K O h1 31
  · rw [m1]; exact G.hA
  · rw [m0]; exact O.mul_nonneg _ _ (B2Box.cN_nn K O h1 50) (O.mul_nonneg _ _ hA0 G.hx)
  · rw [m1]; exact G.hu
  · rw [m0]; exact O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (O.mul_nonneg _ _ G.hX G.hx)
  · rw [m1]; exact G.ht

theorem nn0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A X x : R) (G : Reg K O A X x) :
    O.le K.zero (PolyBox.evNest K (cN K 31) A (K.mul (cN K 50) (K.mul A x)) (cN K 9) (K.mul (cN K 4) (K.mul X x)) K.one
      78 5 0 VL3Data.T0) := by
  have C := cells K O h1 A X x G
  exact leaf K O h1 h10 _ _ _ _ _ _ 78 5 0 C.1.1 C.1.2 C.2.1.1 C.2.1.2 C.2.2.1 C.2.2.2 VL3Data.T0 VL3Chk.ck0

theorem nn1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A X x : R) (G : Reg K O A X x) :
    O.le K.zero (PolyBox.evNest K (cN K 31) A (K.mul (cN K 50) (K.mul A x)) (cN K 9) (K.mul (cN K 4) (K.mul X x)) K.one
      82 6 0 VL3Data.T1) := by
  have C := cells K O h1 A X x G
  exact leaf K O h1 h10 _ _ _ _ _ _ 82 6 0 C.1.1 C.1.2 C.2.1.1 C.2.1.2 C.2.2.1 C.2.2.2 VL3Data.T1 VL3Chk.ck1

theorem nn2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A X x : R) (G : Reg K O A X x) :
    O.le K.zero (PolyBox.evNest K (cN K 31) A (K.mul (cN K 50) (K.mul A x)) (cN K 9) (K.mul (cN K 4) (K.mul X x)) K.one
      84 7 0 VL3Data.T2) := by
  have C := cells K O h1 A X x G
  exact leaf K O h1 h10 _ _ _ _ _ _ 84 7 0 C.1.1 C.1.2 C.2.1.1 C.2.1.2 C.2.2.1 C.2.2.2 VL3Data.T2 VL3Chk.ck2

theorem nn3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A X x : R) (G : Reg K O A X x) :
    O.le K.zero (PolyBox.evNest K (cN K 31) A (K.mul (cN K 50) (K.mul A x)) (cN K 9) (K.mul (cN K 4) (K.mul X x)) K.one
      84 8 7 VL3Data.T3) := by
  have C := cells K O h1 A X x G
  exact leaf K O h1 h10 _ _ _ _ _ _ 84 8 7 C.1.1 C.1.2 C.2.1.1 C.2.1.2 C.2.2.1 C.2.2.2 VL3Data.T3 VL3Chk.ck3

end VL3Nn

#print axioms VL3Nn.leaf
#print axioms VL3Nn.m0
#print axioms VL3Nn.m1
#print axioms VL3Nn.cells
#print axioms VL3Nn.nn0
#print axioms VL3Nn.nn1
#print axioms VL3Nn.nn2
#print axioms VL3Nn.nn3
