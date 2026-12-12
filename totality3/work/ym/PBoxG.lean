/-
  ym/PBoxG — T45, G56e-4b5 [T1] (R2a-7d): PBoxQ.nn2q with general scales: a polynomial P(w, q) is ≥ 0 on
  sw·w ∈ [l, l + d + 1], sq·q ∈ [k, k + e + 1] once its scaled Bernstein tensor passes PolyBox.check and the
  RingD link L·P = evNest(sw·w, sq·q) holds (e.g. sq = 1000 for q-cells of width 1/1000); and the head split for S ≥ 1:
      s_split1   0 ≤ A, 0 ≤ A + B  ⇒  0 ≤ (j + 1)·A + B
  Lean 4 core only, no axioms.
-/
import ym.PBoxQ

namespace PBoxG

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem nn2g (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w q P : R) (sw sq l d k e n1 n2 L : Nat)
    (a0 : O.le (K.mul (cN K l) K.one) (K.mul (cN K sw) w)) (a1 : O.le (K.mul (cN K sw) w) (K.mul (cN K (l + (d + 1))) K.one))
    (b0 : O.le (K.mul (cN K k) K.one) (K.mul (cN K sq) q)) (b1 : O.le (K.mul (cN K sq) q) (K.mul (cN K (k + (e + 1))) K.one))
    (T : List (List (List (Nat × Nat)))) (hc : PolyBox.check l (d + 1) n1 k (e + 1) n2 0 1 0 T = true)
    (hL : K.mul (cN K (L + 1)) P = PolyBox.evNest K (K.mul (cN K sw) w) K.one (K.mul (cN K sq) q) K.one K.one K.one n1 n2 0 T) :
    O.le K.zero P := by
  have z0 : K.mul (cN K 0) K.one = K.zero := by
    show K.mul K.zero K.one = K.zero
    lib_ring
  have z1 : K.mul (cN K (0 + 1)) K.one = K.one := by
    show K.mul (K.add K.one K.zero) K.one = K.one
    lib_ring
  have c0 : O.le (K.mul (cN K 0) K.one) K.one := by rw [z0]; exact h1
  have c1 : O.le K.one (K.mul (cN K (0 + 1)) K.one) := by rw [z1]; exact O.le_refl _
  have hb := PolyBox.box3_nn K O h1 _ _ _ _ _ _ _ _ _ _ _ _ l (d + 1) n1 k (e + 1) n2 0 1 0
    (B2Box.hX_gen K (K.mul (cN K sw) w) K.one l) (B2Box.hAB_gen K (K.mul (cN K sw) w) K.one l (d + 1))
    (B2Box.hX_gen K (K.mul (cN K sq) q) K.one k) (B2Box.hAB_gen K (K.mul (cN K sq) q) K.one k (e + 1))
    (B2Box.hX_gen K K.one K.one 0) (B2Box.hAB_gen K K.one K.one 0 1)
    (B2Box.sub_nn K O _ _ a0) (B2Box.sub_nn K O _ _ a1) (B2Box.sub_nn K O _ _ b0) (B2Box.sub_nn K O _ _ b1)
    (B2Box.sub_nn K O _ _ c0) (B2Box.sub_nn K O _ _ c1) T hc
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 d) n1)
    (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 e) n2)) (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 0) 0)
  have e' := B2Box.nn_cancel K O _ _ hP hb
  rw [← hL] at e'
  exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 L) e'

/-- head positivity for S ≥ 1: 0 ≤ A, 0 ≤ A + B ⇒ 0 ≤ (j + 1)·A + B -/
theorem s_split1 (h1 : O.le K.zero K.one) (j : Nat) (A B : R) (hA : O.le K.zero A)
    (hAB : O.le K.zero (K.add A B)) :
    O.le K.zero (K.add (K.mul (cN K (j + 1)) A) B) := by
  rw [cN_add K j 1]
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 j) hA) hAB) (N0Close.le_eq K O _ _ ?_)
  have c1 : cN K 1 = K.one := by unfold cN; lib_ring
  rw [c1]
  generalize cN K j = s
  lib_ring

end PBoxG

#print axioms PBoxG.nn2g
#print axioms PBoxG.s_split1
