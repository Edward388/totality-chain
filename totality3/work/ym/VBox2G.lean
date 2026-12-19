/-
  ym/VBox2G — T45, W-pos single-ball route (W1): the two-variable Bernstein cell check of PBox2 with general scales,
      nn2g   l₁ ≤ s₁·w ≤ l₁ + d₁ + 1,  l₂ ≤ s₂·q ≤ l₂ + d₂ + 1,  check l₁ (d₁+1) n₁ l₂ (d₂+1) n₂ 0 1 0 T = true,
             cN (L+1)·P = evNest (s₁w) 1 (s₂q) 1 1 1 n₁ n₂ 0 T   ⇒  0 ≤ P
  (the third variable is the constant 1, degree 0).  Lean 4 core only, no axioms.
-/
import ym.PBox2

namespace VBox2G

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem nn2g (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w q P : R) (s1 s2 l d l2 d2 n1 n2 L : Nat)
    (a0 : O.le (K.mul (cN K l) K.one) (K.mul (cN K s1) w)) (a1 : O.le (K.mul (cN K s1) w) (K.mul (cN K (l + (d + 1))) K.one))
    (b0 : O.le (K.mul (cN K l2) K.one) (K.mul (cN K s2) q)) (b1 : O.le (K.mul (cN K s2) q) (K.mul (cN K (l2 + (d2 + 1))) K.one))
    (T : List (List (List (Nat × Nat)))) (hc : PolyBox.check l (d + 1) n1 l2 (d2 + 1) n2 0 1 0 T = true)
    (hL : K.mul (cN K (L + 1)) P = PolyBox.evNest K (K.mul (cN K s1) w) K.one (K.mul (cN K s2) q) K.one K.one K.one n1 n2 0 T) :
    O.le K.zero P := by
  have z0 : K.mul (cN K 0) K.one = K.zero := by
    show K.mul K.zero K.one = K.zero
    lib_ring
  have z1 : K.mul (cN K (0 + 1)) K.one = K.one := by
    show K.mul (K.add K.one K.zero) K.one = K.one
    lib_ring
  have c0 : O.le (K.mul (cN K 0) K.one) K.one := by rw [z0]; exact h1
  have c1 : O.le K.one (K.mul (cN K (0 + 1)) K.one) := by rw [z1]; exact O.le_refl _
  have hb := PolyBox.box3_nn K O h1 _ _ _ _ _ _ _ _ _ _ _ _ l (d + 1) n1 l2 (d2 + 1) n2 0 1 0
    (B2Box.hX_gen K (K.mul (cN K s1) w) K.one l) (B2Box.hAB_gen K (K.mul (cN K s1) w) K.one l (d + 1))
    (B2Box.hX_gen K (K.mul (cN K s2) q) K.one l2) (B2Box.hAB_gen K (K.mul (cN K s2) q) K.one l2 (d2 + 1))
    (B2Box.hX_gen K K.one K.one 0) (B2Box.hAB_gen K K.one K.one 0 1)
    (B2Box.sub_nn K O _ _ a0) (B2Box.sub_nn K O _ _ a1) (B2Box.sub_nn K O _ _ b0) (B2Box.sub_nn K O _ _ b1)
    (B2Box.sub_nn K O _ _ c0) (B2Box.sub_nn K O _ _ c1) T hc
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 d) n1)
    (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 d2) n2)) (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) 0)
  have e := B2Box.nn_cancel K O _ _ hP hb
  rw [← hL] at e
  exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 L) e

end VBox2G

#print axioms VBox2G.nn2g
