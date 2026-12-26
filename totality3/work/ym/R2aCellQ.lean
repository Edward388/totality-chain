/-
  ym/R2aCellQ — T45, G56e-4b5 [T1] (R2a-7f): soundness of one generated cell certificate in the large-ε range
  (ε = x/u ≥ 1/20), where Q = q^{2m} is placed by 0 ≤ Q and Q·(u + 6x) ≤ u (Bernoulli, τ = m·u ≥ 3):
      (C+1)·u^N·(u + 6x)^d·Φ  =  toE3(QA, QB, X2, W2, X1, W1, d, n2, n1, T),
      QA = Q·(u + 6x),  QB = u − Q·(u + 6x)            (var 0 = u, var 1 = x, var 2 = Q)
  with a tensor T of nonnegative entries.  If the six atoms are ≥ 0, u > 0 and x ≥ 0, then Φ ≥ 0:
      cell_nnQ
  Lean 4 core only, no axioms.
-/
import ym.R2aCell

namespace R2aCellQ

open YMChain LinkIntegral SU2Char

/-- u + 6x -/
def SE : LibRing.E := .add (.var 0) (.mul (.const 6) (.var 1))

/-- QA = Q·(u + 6x) -/
def QAE : LibRing.E := .mul (.var 2) SE

/-- QB = u − Q·(u + 6x) -/
def QBE : LibRing.E := .add (.var 0) (.neg QAE)

/-- the certificate left side (C+1)·u^N·(u + 6x)^d·Φ -/
def lhs (C N d : Nat) (Φ : LibRing.E) : LibRing.E :=
  .mul (.mul (.mul (.const (Int.ofNat (C + 1))) (.pow (.var 0) N)) (.pow SE d)) Φ

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem spos (h1 : O.le K.zero K.one) (u x : R) (hu : YMChain.Pos K O u) (hx : O.le K.zero x) :
    YMChain.Pos K O (K.add u (K.mul (cN K 6) x)) := by
  have hA : O.le K.zero (K.mul (cN K 6) x) := O.mul_nonneg _ _ (BDom.cnn K O h1 6) hx
  generalize K.mul (cN K 6) x = A at hA
  have hD : O.le K.zero (K.add u A) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ hu.1 hA)
  refine ⟨hD, fun e => hu.2 ?_⟩
  have l : O.le u (K.add u A) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ (O.le_refl u) hA)
  rw [e] at l
  exact O.le_antisymm _ _ l hu.1

theorem cell_nnQ (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x Q : R) (hu : YMChain.Pos K O u)
    (hx : O.le K.zero x) (C N d n1 n2 : Nat) (Φ X1 W1 X2 W2 : LibRing.E) (T : List (List (List (Nat × Nat))))
    (hc : RingD.check (lhs C N d Φ) (RingD.toE3 QAE QBE X2 W2 X1 W1 d n2 n1 T) = true)
    (hT : PolyMono2.nn3 T = true)
    (hX1 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) X1))
    (hW1 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) W1))
    (hX2 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) X2))
    (hW2 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) W2))
    (hQA : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) QAE))
    (hQB : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) QBE)) :
    O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) Φ) := by
  have e := RingD.sound K (LibRing.asg K [u, x, Q]) _ _ hc
  rw [RingD.eval_toE3] at e
  have nn := PolyMono2.nest_nn K O h1 _ _ _ _ _ _ hQA hQB hX2 hW2 hX1 hW1 d n2 n1 T hT
  rw [← e] at nn
  have nn2 : O.le K.zero (K.mul (K.mul (K.mul (cN K (C + 1)) (LibRing.pw K u N))
      (LibRing.pw K (K.add u (K.mul (cN K 6) x)) d)) (LibRing.eval K (LibRing.asg K [u, x, Q]) Φ)) := nn
  rw [PHead.pw_pwR K u N, PHead.pw_pwR K (K.add u (K.mul (cN K 6) x)) d] at nn2
  exact B2Box.nn_cancel K O _ _
    (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (R2aPos.cpos K O h1 h10 C) (R2aPos.pw_pos K O h1 h10 u hu N))
      (R2aPos.pw_pos K O h1 h10 _ (spos K O h1 u x hu hx) d)) nn2

end R2aCellQ

#print axioms R2aCellQ.spos
#print axioms R2aCellQ.cell_nnQ
