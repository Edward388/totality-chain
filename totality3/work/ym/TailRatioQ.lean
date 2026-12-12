/-
  ym/TailRatioQ — T45, G56e-4b5 [T1], large L: for h(d) = q^{d²} the ratio hypothesis of TailRatio holds as soon
  as 16·q^{2S+3} ≤ 3 (S = σ+1; i.e. S ≳ 0.42/s):
      gj_form   G_e = e(2S+e)·q^{(S+e)²}
      gj_nn     0 ≤ G_e
      gj_half   16q^{2S+3} ≤ 3  ⇒  2G_{e+2} ≤ G_{e+1}      (8t_{e+1} − 3t_{e+2} = 10σe + 4σ + 14e + 5e² ≥ 0)
      tj0_q     16q^{2S+3} ≤ 3  ⇒  G_1 ≤ T_σ,n+1(φ_S)
  Lean 4 core only, no axioms.
-/
import ym.TailRatio
import ym.T1a

namespace TailRatioQ

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem gj_form (q : R) (σ e : Nat) :
    TailJ0.Gj K (T1a.hq K q) σ e
      = K.mul (K.mul (cN K e) (K.add (K.mul (cN K 2) (cN K (σ + 1))) (cN K e))) (pwR K q ((σ + 1 + e) * (σ + 1 + e))) := by
  unfold TailJ0.Gj TailLin.phi T1a.hq
  rw [cN_add K (σ + 1) e]
  generalize pwR K q ((σ + 1 + e) * (σ + 1 + e)) = P
  generalize cN K (σ + 1) = s
  generalize cN K e = c
  unfold SU2Char.cN; ring_z

theorem gj_nn (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (σ e : Nat) :
    O.le K.zero (TailJ0.Gj K (T1a.hq K q) σ e) := by
  rw [gj_form]
  exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 e)
    (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 2) (BDom.cnn K O h1 (σ + 1))) (BDom.cnn K O h1 e)))
    (BDom.pwN K O h1 q hq0 _)

theorem gj_half (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one)
    (σ : Nat) (hw : O.le (K.mul (cN K 16) (pwR K q (2 * (σ + 1) + 3))) (cN K 3)) (e : Nat) :
    O.le (K.mul (K.add K.one K.one) (TailJ0.Gj K (T1a.hq K q) σ (e + 1 + 1))) (TailJ0.Gj K (T1a.hq K q) σ (e + 1)) := by
  rw [gj_form, gj_form]
  have ex : (σ + 1 + (e + 1 + 1)) * (σ + 1 + (e + 1 + 1))
      = (σ + 1 + (e + 1)) * (σ + 1 + (e + 1)) + ((2 * (σ + 1) + 3) + 2 * e) := by lib_nat
  rw [ex, GKS.pwR_add K q ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1))) ((2 * (σ + 1) + 3) + 2 * e),
    GKS.pwR_add K q (2 * (σ + 1) + 3) (2 * e)]
  have hP := BDom.pwN K O h1 q hq0 ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1)))
  have hw0 := BDom.pwN K O h1 q hq0 (2 * (σ + 1) + 3)
  have hu0 := BDom.pwN K O h1 q hq0 (2 * e)
  have hu1 := BDom.pwL K O q hq0 hq1 (2 * e)
  generalize pwR K q ((σ + 1 + (e + 1)) * (σ + 1 + (e + 1))) = P at hP ⊢
  generalize pwR K q (2 * (σ + 1) + 3) = w at hw hw0 ⊢
  generalize pwR K q (2 * e) = u at hu0 hu1 ⊢
  rw [show cN K (e + 1 + 1) = K.add K.one (K.add K.one (cN K e)) from rfl,
    show cN K (e + 1) = K.add K.one (cN K e) from rfl,
    show cN K (σ + 1) = K.add K.one (cN K σ) from rfl]
  have ha := BDom.cnn K O h1 σ
  have hc := BDom.cnn K O h1 e
  generalize cN K σ = a at ha ⊢
  generalize cN K e = c at hc ⊢
  -- X = (c+2)(2(a+1) + c + 2) ≥ 0
  have hX : O.le K.zero (K.mul (K.add K.one (K.add K.one c))
      (K.add (K.mul (cN K 2) (K.add K.one a)) (K.add K.one (K.add K.one c)))) := by
    have p1 : O.le K.zero (K.add K.one (K.add K.one c)) :=
      HeatGoodL.add_nn K O _ _ h1 (HeatGoodL.add_nn K O _ _ h1 hc)
    exact O.mul_nonneg _ _ p1 (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ (BDom.cnn K O h1 2) (HeatGoodL.add_nn K O _ _ h1 ha)) p1)
  have T1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 2) hX) hP) hu0)
    (BDom.subNN K O _ _ hw)
  have T2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 6) hX) hP) (BDom.subNN K O _ _ hu1)
  -- D = 10ac + 4a + 14c + 5c² ≥ 0
  have hD : O.le K.zero (K.add (K.add (K.add (K.mul (cN K 10) (K.mul a c)) (K.mul (cN K 4) a)) (K.mul (cN K 14) c))
      (K.mul (cN K 5) (K.mul c c))) :=
    HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ (BDom.cnn K O h1 10) (O.mul_nonneg _ _ ha hc)) (O.mul_nonneg _ _ (BDom.cnn K O h1 4) ha))
      (O.mul_nonneg _ _ (BDom.cnn K O h1 14) hc)) (O.mul_nonneg _ _ (BDom.cnn K O h1 5) (O.mul_nonneg _ _ hc hc))
  have T3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 2) hD) hP
  have hsum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ T1 T2) T3
  have hP16 : YMChain.Pos K O (cN K 16) := BDom.posS K O h1 h10 15
  apply B3Box.cancelN K O (cN K 16) _ _ hP16
  apply DiagCIg.le_of_sub K O
  refine O.le_trans _ _ _ hsum (N0Close.le_eq K O _ _ ?_)
  unfold SU2Char.cN; ring_z

theorem tj0_q (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one)
    (σ : Nat) (hw : O.le (K.mul (cN K 16) (pwR K q (2 * (σ + 1) + 3))) (cN K 3)) (n : Nat) :
    O.le (TailJ0.Gj K (T1a.hq K q) σ 1)
      (AltSplit.Tl K (TailLin.phi K (T1a.hq K q) (cN K (σ + 1))) σ (n + 1)) :=
  TailRatio.tj0_half K O (T1a.hq K q) σ (fun e => gj_nn K O h1 q hq0 σ (e + 1))
    (fun e => gj_half K O h1 h10 q hq0 hq1 σ hw e) n

end TailRatioQ

#print axioms TailRatioQ.gj_form
#print axioms TailRatioQ.gj_nn
#print axioms TailRatioQ.gj_half
#print axioms TailRatioQ.tj0_q
