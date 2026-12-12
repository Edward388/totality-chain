/-
  ym/DiagFullDec — T45, G56e-4b5 (c): the weighted full alternating sum y^{2M²}·(M²α + β) is nonincreasing in M
  as soon as 2M²(1 − y) ≥ 1 (α = ϑ₄-type sum ≥ 0, β = −qϑ₄′-type sum ≥ 0 enter only through their signs).
    lin_dec   t ≤ 1, t·P ≤ Q, α, β ≥ 0  ⇒  t·(Pα + β) ≤ Qα + β
    pw_ratio  0 ≤ y ≤ 1, 1 ≤ 2M²(1 − y)  ⇒  y^{4M+2}·(M+1)² ≤ M²        (via y^n(1 + n(1 − y)) ≤ 1, GTail.quad_dec)
    full_dec  y^{2(M+1)²}·((M+1)²α + β) ≤ y^{2M²}·(M²α + β)
  Lean 4 core only, no axioms.
-/
import ym.BTail3

namespace DiagFullDec

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem lin_dec (t P Q α β : R) (ht1 : O.le t K.one) (htP : O.le (K.mul t P) Q)
    (hα : O.le K.zero α) (hβ : O.le K.zero β) :
    O.le (K.mul t (K.add (K.mul P α) β)) (K.add (K.mul Q α) β) := by
  have e : K.mul t (K.add (K.mul P α) β) = K.add (K.mul (K.mul t P) α) (K.mul t β) := by lib_ring
  rw [e]
  refine O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ _ htP hα) ?_
  have h2 := O.mul_le_mul_right _ _ _ ht1 hβ
  rw [K.one_mul] at h2
  exact h2

theorem pw_ratio (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (M : Nat)
    (hx : O.le K.one (K.mul (cN K (2 * (M * M))) (K.add K.one (K.neg y)))) :
    O.le (K.mul (pwR K y (4 * M + 2)) (cN K ((M + 1) * (M + 1)))) (cN K (M * M)) := by
  have x0 : O.le K.zero (K.add K.one (K.neg y)) := BDom.subNN K O _ _ hy1
  have q := GTail.quad_dec K O h1 y hy0 hy1 (4 * M + 2)
  have yn0 := BDom.pwN K O h1 y hy0 (4 * M + 2)
  have s1 : O.le (K.mul (pwR K y (4 * M + 2))
      (K.add K.one (K.mul (cN K (4 * M + 2)) (K.add K.one (K.neg y))))) K.one := by
    refine O.le_trans _ _ _ ?_ q
    refine BTail3.le_add_nn K O _ (K.mul (pwR K y (4 * M + 2)) (K.mul (cN K (Bonf3.b2 (4 * M + 2)))
      (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))) _ ?_ ?_
    · rw [← K.distrib]
    · exact O.mul_nonneg _ _ yn0 (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (O.mul_nonneg _ _ x0 x0))
  have s2 : O.le (cN K ((M + 1) * (M + 1)))
      (K.mul (cN K (M * M)) (K.add K.one (K.mul (cN K (4 * M + 2)) (K.add K.one (K.neg y))))) := by
    apply DiagCIg.le_of_sub K O
    refine BDom.nn_of_eq K O _ (K.mul (cN K (2 * M + 1))
      (K.add (K.mul (cN K (2 * (M * M))) (K.add K.one (K.neg y))) (K.neg K.one))) ?_
      (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (BDom.subNN K O _ _ hx))
    repeat (first | rw [SU2CharExp.cN_mul] | rw [cN_add])
    generalize cN K M = m
    generalize K.add K.one (K.neg y) = x
    unfold SU2Char.cN; ring_z
  have s3 := N0CellC.mul_le_l K O _ _ (pwR K y (4 * M + 2)) yn0 s2
  have s4 := N0CellC.mul_le_l K O _ _ (cN K (M * M)) (BDom.cnn K O h1 _) s1
  have e1 : K.mul (pwR K y (4 * M + 2)) (K.mul (cN K (M * M))
      (K.add K.one (K.mul (cN K (4 * M + 2)) (K.add K.one (K.neg y)))))
      = K.mul (cN K (M * M)) (K.mul (pwR K y (4 * M + 2))
      (K.add K.one (K.mul (cN K (4 * M + 2)) (K.add K.one (K.neg y))))) := by lib_ring
  have e2 : K.mul (cN K (M * M)) K.one = cN K (M * M) := by lib_ring
  rw [e1] at s3
  rw [e2] at s4
  exact O.le_trans _ _ _ s3 s4

theorem full_dec (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (M : Nat)
    (hx : O.le K.one (K.mul (cN K (2 * (M * M))) (K.add K.one (K.neg y))))
    (α β : R) (hα : O.le K.zero α) (hβ : O.le K.zero β) :
    O.le (K.mul (pwR K y (2 * ((M + 1) * (M + 1)))) (K.add (K.mul (cN K ((M + 1) * (M + 1))) α) β))
      (K.mul (pwR K y (2 * (M * M))) (K.add (K.mul (cN K (M * M)) α) β)) := by
  have e : 2 * ((M + 1) * (M + 1)) = 2 * (M * M) + (4 * M + 2) := by lib_nat
  rw [e, BDom.pwA K y (2 * (M * M)) (4 * M + 2), K.mul_assoc]
  exact N0CellC.mul_le_l K O _ _ _ (BDom.pwN K O h1 y hy0 _)
    (lin_dec K O _ _ _ α β (BDom.pwL K O y hy0 hy1 _) (pw_ratio K O h1 y hy0 hy1 M hx) hα hβ)

end DiagFullDec

#print axioms DiagFullDec.lin_dec
#print axioms DiagFullDec.pw_ratio
#print axioms DiagFullDec.full_dec
