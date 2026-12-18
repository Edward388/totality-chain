/-
  ym/BTail2 — T45, G56e-4b4c (2)(3): the far-tail term of the telescoping sum of FJ2 (J = j + 1, x = 1 − Q², y = Q²):
      T1(e) ≥ −SC·a_e·(2e + J + 1)·4e·x·(1 + x)^{4e}                         (SC = 54867456000)
      a_e·(1 + x)^{4e} = a_0·(y^{e+J}·(1 + x))^{4e}
      G1(0) ≥ 203212800·81·a_0
  Lean 4 core only, no axioms.
-/
import ym.FJ2
import ym.BTail1

namespace BTail2

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def X (Q : R) : R := K.add K.one (K.neg (pwR K Q 2))

theorem term_lo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j e : Nat) :
    O.le (K.neg (K.mul (K.mul (cN K 54867456000) (FJ2.a K Q j e))
      (K.mul (K.add (cN K (2 * e + (j + 1))) K.one) (K.mul (K.mul (cN K (4 * e)) (X K Q)) (pwR K (K.add K.one (X K Q)) (4 * e))))))
      (FJ2.T1 K Q j e) := by
  have hx : O.le K.zero (X K Q) := BDom.subNN K O _ _ (BDom.pwL K O Q hQ0 hQ1 2)
  have hD := BTail1.trD_up K O h1 (pwR K Q 2) hx (4 * e) 7
  have hA : O.le K.zero (K.mul (cN K 54867456000) (FJ2.a K Q j e)) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 _) (FJ2.a_nn K O h1 Q hQ0 j e)
  have hC : O.le K.zero (K.add (cN K (2 * e + (j + 1))) K.one) := HeatGoodL.add_nn K O _ _ (BDom.cnn K O h1 _) h1
  apply DiagCIg.le_of_sub K O
  refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ hA (O.mul_nonneg _ _ (O.mul_nonneg _ _ hA hC) (BDom.subNN K O _ _ hD)))
  unfold FJ2.T1 FJ2.tauB X
  generalize FJ2.a K Q j e = a; generalize cN K 54867456000 = c; generalize cN K (2 * e + (j + 1)) = m
  generalize BonfK.Tr K (pwR K Q 2) (4 * e) 7 = t
  generalize K.mul (K.mul (cN K (4 * e)) (K.add K.one (K.neg (pwR K Q 2)))) (pwR K (K.add K.one (K.add K.one (K.neg (pwR K Q 2)))) (4 * e)) = u
  lib_ring

theorem a_w (Q : R) (j e : Nat) :
    K.mul (FJ2.a K Q j e) (pwR K (K.add K.one (X K Q)) (4 * e)) =
      K.mul (FJ2.a K Q j 0) (pwR K (K.mul (pwR K (pwR K Q 2) (e + (j + 1))) (K.add K.one (X K Q))) (4 * e)) := by
  unfold FJ2.a
  have ex : 2 * (2 * e + (j + 1)) * (2 * e + (j + 1)) + (4 * (j + 1) + 2) =
      (2 * (2 * 0 + (j + 1)) * (2 * 0 + (j + 1)) + (4 * (j + 1) + 2)) + 2 * ((e + (j + 1)) * (4 * e)) := by lib_nat
  rw [ex, BDom.pwA K Q (2 * (2 * 0 + (j + 1)) * (2 * 0 + (j + 1)) + (4 * (j + 1) + 2)) (2 * ((e + (j + 1)) * (4 * e))),
    ← BDom.pwP K Q 2 ((e + (j + 1)) * (4 * e)), ← BDom.pwP K (pwR K Q 2) (e + (j + 1)) (4 * e),
    BDom.pwM K (pwR K (pwR K Q 2) (e + (j + 1))) (K.add K.one (X K Q)) (4 * e)]
  generalize pwR K Q (2 * (2 * 0 + (j + 1)) * (2 * 0 + (j + 1)) + (4 * (j + 1) + 2)) = p
  generalize pwR K (pwR K (pwR K Q 2) (e + (j + 1))) (4 * e) = q
  generalize pwR K (K.add K.one (X K Q)) (4 * e) = w
  lib_ring

theorem G0_lo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j : Nat) :
    O.le (K.mul (K.mul (cN K 203212800) (cN K 81)) (FJ2.a K Q j 0)) (FJ2.G1 K Q j 0) := by
  have hx : O.le K.zero (X K Q) := BDom.subNN K O _ _ (BDom.pwL K O Q hQ0 hQ1 2)
  have hL := FJ2.Lj_nn K O h1 Q j hx
  have ha := FJ2.a_nn K O h1 Q hQ0 j 0
  apply DiagCIg.le_of_sub K O
  refine BDom.nn_of_eq K O _ _ ?_ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 203212800)
    (BDom.cnn K O h1 30)) hL) ha)
  unfold FJ2.G1 FJ2.P FJ2.pp
  generalize FJ2.a K Q j 0 = a; generalize cN K (j + 1) = J; generalize pwR K Q 2 = y
  unfold SU2Char.cN; ring_z

end BTail2

#print axioms BTail2.term_lo
#print axioms BTail2.a_w
#print axioms BTail2.G0_lo
