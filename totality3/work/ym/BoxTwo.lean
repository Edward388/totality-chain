/-
  ym/BoxTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15ca): the pivots of the form of the action, all colours, for the box and for the box doubled in time.
    count    the doubled box has three variables less than two boxes
    nums     from the bound for the plane form and that for the axis form with pairs to the product
    twice    **m² ∏p(FF₂) ≤ L² (∏p(FF))²** for the forms FF of ym/GridBox, the box with 2^i times and the mass μ and the box with 2^(i+1) times and the mass μ',
             with m and L explicit in μ, the ratio p of the sides and the volume (Ka, Kb)
  The twist in time is 1; other twists in time are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridBox

namespace BoxTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open OrthSys OpHodge SiteForm GaugeLow TreeMass RootUp HalfOb BoxShift TreeAll AxOne GridBox
open PivAdd (PD pd pd_nn)
open PivFun (Is)
open NumSys (nj)
open BoxAt (u1)

/-- the numbers of the variables -/
theorem count {i j : Nat} {T : Trs i j} {T2 : Trs (i + 1) j} (S : Sg T) (S2 : Sg T2) : T2.b + S2.b + 3 = (T.b + S.b) + (T.b + S.b) := by
  have a : S.b = 4 + T.v * 3 := TreeLink.ad_c T.v _ _ (S.hM.symm.trans (by lib_nat))
  have a2 : S2.b = 4 + T2.v * 3 := TreeLink.ad_c T2.v _ _ (S2.hM.symm.trans (by lib_nat))
  have v : T2.v + 1 = (T.v + 1) + (T.v + 1) := by
    rw [T2.hv, T.hv]
    rfl
  have v' : T2.v = T.v + T.v + 1 := Nat.succ.inj (v.trans (by lib_nat))
  rw [S2.two, S.two, a, a2, v']
  generalize T.v = x
  lib_nat

theorem nums (k C s1 s2 p1 p2 : Q) (k0 : ratO.le ratR.zero k) (C0 : ratO.le ratR.zero C) (s10 : ratO.le ratR.zero s1) (s20 : ratO.le ratR.zero s2) (p20 : ratO.le ratR.zero p2)
    (h1 : ratO.le (ratR.mul (ratR.mul k k) p2) (ratR.mul (ratR.mul C C) (ratR.mul p1 p1)))
    (h2 : ratO.le (ratR.mul (ratR.mul k k) (ratR.mul s2 s2)) (ratR.mul (ratR.mul C C) (ratR.mul (ratR.mul s1 s1) (ratR.mul s1 s1)))) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul k k) (ratR.mul k k)) (ratR.mul s2 p2)) (ratR.mul (ratR.mul (ratR.mul C (ratR.add C k)) (ratR.mul C (ratR.add C k))) (ratR.mul (ratR.mul s1 p1) (ratR.mul s1 p1))) := by
  have q := CorrAny.of_sq (ratR.mul k s2) (ratR.mul C (ratR.mul s1 s1)) (ratO.mul_nonneg _ _ C0 (TwistGap.sq0 ratR ratO s1)) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ h2 (R2aAbs.leq ratR ratO _ _ (by lib_ring))))
  have kp := ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO k) p20
  have ks := ratO.mul_nonneg _ _ k0 (ratO.mul_nonneg _ _ C0 (TwistGap.sq0 ratR ratO s1))
  have r := TwistGap.sq0 ratR ratO (ratR.mul s1 p1)
  have CC := TwistGap.sq0 ratR ratO C
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ k0 kp) (to_sub ratR ratO _ _ q)) (ratO.mul_nonneg _ _ ks (to_sub ratR ratO _ _ h1)))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ CC (nn_add ratR ratO _ _ CC (TwistGap.sq0 ratR ratO k))) r) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ CC (ratO.mul_nonneg _ _ C0 k0)) r))) ?_
  lib_ring

/-- the constants -/
def Ka (p : Nat) (μ : Q) : Q := ratR.mul (PivGau.pc (ratR.mul μ μ) 2) (ratR.mul (ModeRat.k1 p) (ModeRat.k1 p))
def Kb (p v : Nat) (μ c : Q) : Q := ratR.mul (GaugeTwo.Ch 2 (v + v) μ) (ratR.mul (ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)) (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)))) (PivGau.pc (Kg 4 μ) 2))

/-- **the box doubled in time** -/
theorem twice (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hi : nj i 1 = n + n) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (hμ' : Pos ratR ratO μ') (c0 : ratO.le ratR.zero c) (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : Trs i (j + 1)) (T2 : Trs (i + 1) (j + 1)) (S : Sg T) (S2 : Sg T2) (hm : ratO.le (ratR.mul μ' (Cm 4 (T2.v + T2.v))) μ)
    (k0 : ratO.le ratR.zero (Ka p μ)) (C0 : ratO.le ratR.zero (Kb p T2.v μ c)) :
    ∃ (E : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E (FF S u1 w1 w2 w3 μ) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 μ') ∧
      ratO.le (ratR.mul (ratR.mul (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (Ka p μ) (Ka p μ))) (pd (T2.b + S2.b) E2))
        (ratR.mul (ratR.mul (ratR.mul (Kb p T2.v μ c) (ratR.add (Kb p T2.v μ c) (Ka p μ))) (ratR.mul (Kb p T2.v μ c) (ratR.add (Kb p T2.v μ c) (Ka p μ)))) (ratR.mul (pd (T.b + S.b) E) (pd (T.b + S.b) E))) := by
  have c1 := ScalDbl.c_1
  obtain ⟨D1, d1⟩ := AxOne.ex S μ hμ
  obtain ⟨D1', d1'⟩ := AxOne.ex S2 μ' hμ'
  obtain ⟨Dp, dp⟩ := GaugeBox.ex (T.T u1 w1 w2 w3) c1 h1 h2 h3 μ hμ
  obtain ⟨Dp', dp'⟩ := GaugeBox.ex (T2.T u1 w1 w2 w3) c1 h1 h2 h3 μ' hμ'
  obtain ⟨Da, da⟩ := GaugeBox.ex (T.T u1 u1 u1 u1) c1 c1 c1 c1 μ hμ
  obtain ⟨Da', da'⟩ := GaugeBox.ex (T2.T u1 u1 u1 u1) c1 c1 c1 c1 μ' hμ'
  have a := GaugeBox.twice i j p g n hH hT hi w1 w2 w3 h1 h2 h3 μ μ' c hμ hμ'.1 c0 hc (T.T u1 w1 w2 w3) (T2.T u1 w1 w2 w3) hm Dp dp Dp' dp'
  have b := GaugeBox.twice i j p g n hH hT hi u1 u1 u1 c1 c1 c1 μ μ' c hμ hμ'.1 c0 hc (T.T u1 u1 u1 u1) (T2.T u1 u1 u1 u1) hm Da da Da' da'
  have e1 : pd (T.T u1 u1 u1 u1).b Da = ratR.mul (pd S.b D1) (pd S.b D1) := AxOne.pair S μ D1 d1 Da da
  have e2 : pd (T2.T u1 u1 u1 u1).b Da' = ratR.mul (pd S2.b D1') (pd S2.b D1') := AxOne.pair S2 μ' D1' d1' Da' da'
  rw [e1, e2] at b
  obtain ⟨E, x1, x2⟩ := GridBox.piv S u1 w1 w2 w3 μ D1 d1 Dp dp
  obtain ⟨E2, y1, y2⟩ := GridBox.piv S2 u1 w1 w2 w3 μ' D1' d1' Dp' dp'
  refine ⟨E, E2, x1, y1, ?_⟩
  rw [x2, y2]
  exact nums _ _ _ _ _ _ k0 C0 (pd_nn _ D1 d1.1) (pd_nn _ D1' d1'.1) (pd_nn _ Dp' dp'.1) a b

end BoxTwo
#print axioms BoxTwo.count
#print axioms BoxTwo.nums
#print axioms BoxTwo.twice
