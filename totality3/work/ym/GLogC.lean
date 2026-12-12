/-
  ym/GLogC — T45, G56e-4b5 [T1] route (P): the j = 0 tail sequence G_e = e(2S+e)q^{(S+e)²} (h = q^{d²}) is
  log-concave, so its ratios r_e = G_{e+1}/G_e decrease:
      logc   G_e · G_{e+2} ≤ G_{e+1}²
  ((S+e)² + (S+e+2)² = 2(S+e+1)² + 2, e(e+2) ≤ (e+1)², (2S+e)(2S+e+2) ≤ (2S+e+1)², q² ≤ 1.)
  Lean 4 core only, no axioms.
-/
import ym.TailRatioQ
import ym.QuatUnit

namespace GLogC

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem logc (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ e : Nat) :
    O.le (K.mul (TailJ0.Gj K (T1a.hq K q) σ e) (TailJ0.Gj K (T1a.hq K q) σ (e + 1 + 1)))
      (K.mul (TailJ0.Gj K (T1a.hq K q) σ (e + 1)) (TailJ0.Gj K (T1a.hq K q) σ (e + 1))) := by
  rw [TailRatioQ.gj_form, TailRatioQ.gj_form, TailRatioQ.gj_form]
  have ex1 : (σ + 1 + e) * (σ + 1 + e) + (σ + 1 + (e + 1 + 1)) * (σ + 1 + (e + 1 + 1))
      = ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1)) + (σ + 1 + (e + 1)) * (σ + 1 + (e + 1))) + 2 := by lib_nat
  have pw : K.mul (pwR K q ((σ + 1 + e) * (σ + 1 + e))) (pwR K q ((σ + 1 + (e + 1 + 1)) * (σ + 1 + (e + 1 + 1))))
      = K.mul (K.mul (pwR K q ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1)))) (pwR K q ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1)))))
          (pwR K q 2) := by
    rw [← GKS.pwR_add K q ((σ + 1 + e) * (σ + 1 + e)) ((σ + 1 + (e + 1 + 1)) * (σ + 1 + (e + 1 + 1))), ex1, GKS.pwR_add K q (((σ + 1 + (e + 1)) * (σ + 1 + (e + 1))) + ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1)))) 2, GKS.pwR_add K q ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1))) ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1)))]
  have hP := BDom.pwN K O h1 q hq0 ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1)))
  have hq2 := BDom.pwL K O q hq0 hq1 2
  have hq20 := BDom.pwN K O h1 q hq0 2
  have ha := BDom.cnn K O h1 σ
  have hc := BDom.cnn K O h1 e
  -- rewrite the products of coefficient and power parts
  have eL : K.mul (K.mul (K.mul (cN K e) (K.add (K.mul (cN K 2) (cN K (σ + 1))) (cN K e)))
        (pwR K q ((σ + 1 + e) * (σ + 1 + e))))
      (K.mul (K.mul (cN K (e + 1 + 1)) (K.add (K.mul (cN K 2) (cN K (σ + 1))) (cN K (e + 1 + 1))))
        (pwR K q ((σ + 1 + (e + 1 + 1)) * (σ + 1 + (e + 1 + 1)))))
      = K.mul (K.mul (K.mul (cN K e) (K.add (K.mul (cN K 2) (cN K (σ + 1))) (cN K e)))
          (K.mul (cN K (e + 1 + 1)) (K.add (K.mul (cN K 2) (cN K (σ + 1))) (cN K (e + 1 + 1)))))
        (K.mul (pwR K q ((σ + 1 + e) * (σ + 1 + e))) (pwR K q ((σ + 1 + (e + 1 + 1)) * (σ + 1 + (e + 1 + 1))))) := by
    lib_ring
  rw [eL, pw]
  generalize pwR K q ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1))) = P at hP ⊢
  generalize pwR K q 2 = q2 at hq2 hq20 ⊢
  rw [show cN K (e + 1 + 1) = K.add K.one (K.add K.one (cN K e)) from rfl,
    show cN K (e + 1) = K.add K.one (cN K e) from rfl,
    show cN K (σ + 1) = K.add K.one (cN K σ) from rfl]
  generalize cN K σ = a at ha ⊢
  generalize cN K e = c at hc ⊢
  -- X = c(2(a+1)+c)·(c+2)(2(a+1)+c+2) ≤ Y = ((c+1)(2(a+1)+c+1))², and 0 ≤ X
  have hX : O.le K.zero (K.mul (K.mul c (K.add (K.mul (cN K 2) (K.add K.one a)) c))
      (K.mul (K.add K.one (K.add K.one c)) (K.add (K.mul (cN K 2) (K.add K.one a)) (K.add K.one (K.add K.one c))))) := by
    have p2 : O.le K.zero (K.add (K.mul (cN K 2) (K.add K.one a)) c) :=
      HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 2) (HeatGoodL.add_nn K O _ _ h1 ha)) hc
    have p3 : O.le K.zero (K.add K.one (K.add K.one c)) := HeatGoodL.add_nn K O _ _ h1 (HeatGoodL.add_nn K O _ _ h1 hc)
    exact O.mul_nonneg _ _ (O.mul_nonneg _ _ hc p2) (O.mul_nonneg _ _ p3 (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ (BDom.cnn K O h1 2) (HeatGoodL.add_nn K O _ _ h1 ha)) p3))
  -- Y − X = A² + B² − 1 = c(c+2) + B²  (A = c+1, B = 2(a+1)+c+1), so RHS − LHS = P²(c(c+2) + B²) + P²·X·(1 − q²)
  have T1 : O.le K.zero (K.mul (K.mul P P) (K.add (K.mul c (K.add K.one (K.add K.one c))) (K.mul (K.add (K.mul (cN K 2) (K.add K.one a)) (K.add K.one c)) (K.add (K.mul (cN K 2) (K.add K.one a)) (K.add K.one c))))) :=
    O.mul_nonneg _ _ (QuatUnit.sq_nn K O P) (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ hc (HeatGoodL.add_nn K O _ _ h1 (HeatGoodL.add_nn K O _ _ h1 hc))) (QuatUnit.sq_nn K O _))
  have T2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (QuatUnit.sq_nn K O P) hX) (BDom.subNN K O _ _ hq2)
  apply DiagCIg.le_of_sub K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ T1 T2) (N0Close.le_eq K O _ _ ?_)
  unfold SU2Char.cN; ring_z

end GLogC

#print axioms GLogC.logc
