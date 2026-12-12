/-
  ym/VFourG — T45, G56e-4b5f (b): the mirror-pair bound in terms of g(k) = 2k·y^{k²}  (0 ≤ y ≤ 1):
      g(j+t+1)g(j+t+d) − g(j+t)g(j+t+d+1)  ≤  g(j+d)g(j+1) − g(j+d+1)g(j).
  Both sides are 4y^{E}·[d + (1 − Z^d)·(·)] with Z = y², and the left one carries the extra factor Z^N,
  N = t(2j+t+d+1); this is VFour.four with A = j(j+d+1).  Lean 4 core only, no axioms.
-/
import ym.VFour
import ym.GKS
import ym.GaussMom
import ym.SU2CharExp
import lib.Semi

namespace VFourG

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def g (y : R) (k : Nat) : R := K.mul (cN K (2 * k)) (pwR K y (k * k))

theorem pp (y : R) (a b c : Nat) (h : a + b = c) : K.mul (pwR K y a) (pwR K y b) = pwR K y c := by
  rw [← h, GKS.pwR_add]

theorem split2 (y : R) (a n : Nat) : pwR K y (a + 2 * n) = K.mul (pwR K y a) (pwR K (pwR K y 2) n) := by
  rw [GKS.pwR_add, GaussMom.pw_pow]

theorem r1 (a b c e : R) : K.mul (K.mul a b) (K.mul c e) = K.mul (K.mul a c) (K.mul b e) := by lib_ring

theorem mirror (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (j t d : Nat) :
    O.le (K.add (K.mul (g K y (j + t + 1)) (g K y (j + t + d))) (K.neg (K.mul (g K y (j + t)) (g K y (j + t + d + 1)))))
      (K.add (K.mul (g K y (j + d)) (g K y (j + 1))) (K.neg (K.mul (g K y (j + d + 1)) (g K y j)))) := by
  have hZ0 : O.le K.zero (pwR K y 2) := NegBin.pw_nn K O y hy0 h1 2
  have hZ1 : O.le (pwR K y 2) K.one := ConeBound.pw_anti K O h1 y hy0 hy1 2 0 (Nat.zero_le 2)
  have F := VFour.four K O h1 (pwR K y 2) hZ0 hZ1 d (t * (2 * j + t + d + 1)) (cN K (j * (j + d + 1))) (BDom.cnn K O h1 _)
  have P4 : O.le K.zero (K.mul (cN K 4) (pwR K y ((j + d) * (j + d) + (j + 1) * (j + 1)))) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 4) (NegBin.pw_nn K O y hy0 h1 _)
  have G := O.mul_le_mul_right _ _ _ F P4
  have e0 : K.mul (pwR K y ((j + d) * (j + d))) (pwR K y ((j + 1) * (j + 1)))
      = pwR K y ((j + d) * (j + d) + (j + 1) * (j + 1)) := pp K y _ _ _ rfl
  have e1 : K.mul (pwR K y ((j + d + 1) * (j + d + 1))) (pwR K y (j * j))
      = K.mul (pwR K y ((j + d) * (j + d) + (j + 1) * (j + 1))) (pwR K (pwR K y 2) d) := by
    rw [pp K y ((j + d + 1) * (j + d + 1)) (j * j) ((j + d) * (j + d) + (j + 1) * (j + 1) + 2 * d) (by lib_nat), split2]
  have e2 : K.mul (pwR K y ((j + t + 1) * (j + t + 1))) (pwR K y ((j + t + d) * (j + t + d)))
      = K.mul (pwR K y ((j + d) * (j + d) + (j + 1) * (j + 1))) (pwR K (pwR K y 2) (t * (2 * j + t + d + 1))) := by
    rw [pp K y ((j + t + 1) * (j + t + 1)) ((j + t + d) * (j + t + d)) ((j + d) * (j + d) + (j + 1) * (j + 1) + 2 * (t * (2 * j + t + d + 1))) (by lib_nat), split2]
  have e3 : K.mul (pwR K y ((j + t) * (j + t))) (pwR K y ((j + t + d + 1) * (j + t + d + 1)))
      = K.mul (K.mul (pwR K y ((j + d) * (j + d) + (j + 1) * (j + 1))) (pwR K (pwR K y 2) (t * (2 * j + t + d + 1))))
          (pwR K (pwR K y 2) d) := by
    rw [pp K y ((j + t) * (j + t)) ((j + t + d + 1) * (j + t + d + 1)) ((j + d) * (j + d) + (j + 1) * (j + 1) + 2 * (t * (2 * j + t + d + 1)) + 2 * d) (by lib_nat), split2, split2]
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ G (N0Close.le_eq K O _ _ ?_))
  · unfold g
    rw [r1 K (cN K (2 * (j + t + 1))) _ (cN K (2 * (j + t + d))) _, r1 K (cN K (2 * (j + t))) _ (cN K (2 * (j + t + d + 1))) _, e2, e3]
    generalize pwR K y ((j + d) * (j + d) + (j + 1) * (j + 1)) = P
    generalize pwR K (pwR K y 2) (t * (2 * j + t + d + 1)) = ZN
    generalize pwR K (pwR K y 2) d = Zd
    repeat (first | rw [SU2CharExp.cN_mul] | rw [SU2Char.cN_add])
    generalize cN K j = J
    generalize cN K t = T
    generalize cN K d = Dv
    unfold SU2Char.cN
    ring_z
  · unfold g
    rw [r1 K (cN K (2 * (j + d))) _ (cN K (2 * (j + 1))) _, r1 K (cN K (2 * (j + d + 1))) _ (cN K (2 * j)) _, e0, e1]
    generalize pwR K y ((j + d) * (j + d) + (j + 1) * (j + 1)) = P
    generalize pwR K (pwR K y 2) d = Zd
    repeat (first | rw [SU2CharExp.cN_mul] | rw [SU2Char.cN_add])
    generalize cN K j = J
    generalize cN K d = Dv
    unfold SU2Char.cN
    ring_z

end VFourG

#print axioms VFourG.pp
#print axioms VFourG.split2
#print axioms VFourG.r1
#print axioms VFourG.mirror
