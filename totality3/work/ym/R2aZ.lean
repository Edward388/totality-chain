/-
  ym/R2aZ — T45, G56e-4b5 [T1] (R2a-4): the end factor z = w^m·q^{m²} of the Boole head.
      t6_nn   0 ≤ a  ⇒  0 ≤ T6(N + 6, a)       (the falling factorials of N + 6 down to order 6 are ≥ 0)
      zb      0 ≤ u, x ≤ 1  ⇒  ((1−u)^{M+6}·T6(M+6, u))·((1−x)^{N+6}·T6(N+6, x)) ≤ 720·720     (ZUp.zup twice)
  Lean 4 core only, no axioms.
-/
import ym.ZUp
import ym.R2aHelp

namespace R2aZ

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem e6 (c a : R) : BinLow.T6 K (K.add c (cN K 6)) a =
    (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (cN K 720) (K.mul K.one K.one)) (K.mul (cN K 720) (K.mul (K.mul K.one (K.add c (cN K 6))) (K.mul K.one a)))) (K.mul (cN K 360) (K.mul (K.mul (K.mul K.one (K.add c (cN K 6))) (K.add c (cN K 5))) (K.mul (K.mul K.one a) a)))) (K.mul (cN K 120) (K.mul (K.mul (K.mul (K.mul K.one (K.add c (cN K 6))) (K.add c (cN K 5))) (K.add c (cN K 4))) (K.mul (K.mul (K.mul K.one a) a) a)))) (K.mul (cN K 30) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.add c (cN K 6))) (K.add c (cN K 5))) (K.add c (cN K 4))) (K.add c (cN K 3))) (K.mul (K.mul (K.mul (K.mul K.one a) a) a) a)))) (K.mul (cN K 6) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.add c (cN K 6))) (K.add c (cN K 5))) (K.add c (cN K 4))) (K.add c (cN K 3))) (K.add c (cN K 2))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one a) a) a) a) a)))) (K.mul (cN K 1) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.add c (cN K 6))) (K.add c (cN K 5))) (K.add c (cN K 4))) (K.add c (cN K 3))) (K.add c (cN K 2))) (K.add c (cN K 1))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one a) a) a) a) a) a)))) := by
  unfold BinLow.T6
  unfold SU2Char.cN
  ring_z

theorem t6_nn (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.zero a) (N : Nat) :
    O.le K.zero (BinLow.T6 K (cN K (N + 6)) a) := by
  rw [cN_add K N 6]
  have hc := BDom.cnn K O h1 N
  generalize cN K N = c at hc ⊢
  rw [e6 K c a]
  exact (R2aHelp.addnn K O _ _ (R2aHelp.addnn K O _ _ (R2aHelp.addnn K O _ _ (R2aHelp.addnn K O _ _ (R2aHelp.addnn K O _ _ (R2aHelp.addnn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 720) (O.mul_nonneg _ _ h1 h1)) (O.mul_nonneg _ _ (BDom.cnn K O h1 720) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (BinLow.fac_nn K O h1 c hc 6)) (O.mul_nonneg _ _ h1 ha)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 360) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (BinLow.fac_nn K O h1 c hc 6)) (BinLow.fac_nn K O h1 c hc 5)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 ha) ha)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 120) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (BinLow.fac_nn K O h1 c hc 6)) (BinLow.fac_nn K O h1 c hc 5)) (BinLow.fac_nn K O h1 c hc 4)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 ha) ha) ha)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 30) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (BinLow.fac_nn K O h1 c hc 6)) (BinLow.fac_nn K O h1 c hc 5)) (BinLow.fac_nn K O h1 c hc 4)) (BinLow.fac_nn K O h1 c hc 3)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 ha) ha) ha) ha)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 6) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (BinLow.fac_nn K O h1 c hc 6)) (BinLow.fac_nn K O h1 c hc 5)) (BinLow.fac_nn K O h1 c hc 4)) (BinLow.fac_nn K O h1 c hc 3)) (BinLow.fac_nn K O h1 c hc 2)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 ha) ha) ha) ha) ha)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 1) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (BinLow.fac_nn K O h1 c hc 6)) (BinLow.fac_nn K O h1 c hc 5)) (BinLow.fac_nn K O h1 c hc 4)) (BinLow.fac_nn K O h1 c hc 3)) (BinLow.fac_nn K O h1 c hc 2)) (BinLow.fac_nn K O h1 c hc 1)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 ha) ha) ha) ha) ha) ha))))

theorem zb (h1 : O.le K.zero K.one) (u x : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (M N : Nat) :
    O.le (K.mul (K.mul (pwR K (K.add K.one (K.neg u)) (M + 6)) (BinLow.T6 K (cN K (M + 6)) u))
        (K.mul (pwR K (K.add K.one (K.neg x)) (N + 6)) (BinLow.T6 K (cN K (N + 6)) x)))
      (K.mul (cN K 720) (cN K 720)) := by
  have a := ZUp.zup K O h1 u hu0 hu1 (M + 6)
  have b := ZUp.zup K O h1 x hx0 hx1 (N + 6)
  have b0 := O.mul_nonneg _ _ (NegBin.pw_nn K O _ (BDom.subNN K O _ _ hx1) h1 (N + 6)) (t6_nn K O h1 x hx0 N)
  have t1 := O.mul_le_mul_right _ _ _ a b0
  have t2 := PolyMono.mul_le_left K O (cN K 720) _ _ (BDom.cnn K O h1 720) b
  exact O.le_trans _ _ _ t1 t2

end R2aZ

#print axioms R2aZ.e6
#print axioms R2aZ.t6_nn
#print axioms R2aZ.zb
