/-
  ym/GaugeBox — T45, CL1-b3 (Band0, region of BandP, step 47m-15be): **the gauge-fixed form of the box doubled in time against the square of that of the box**.
    Tree    a numbering of the sites and links of the box with a tree: ym/TreeLink.box gives one for every box
    ex      the form |curl B|² + μ |B|² on the links off the tree has pivots
    twice   m² q² ∏p(H₂) ≤ (C E K)² (∏p(H))², H₂ of the box with 2^(i+1) times and the mass μ', H of that with 2^i times and the mass μ, μ' (2 + 32 a²) ≤ μ;
            the constants m, q, C, E, K are explicit in μ, the ratio p of the sides, c and the number a of the links of the tree
  No hypothesis on the numbering or the scalar boxes is left.  The constants contain the volume, through a, as powers with a bounded exponent and as (1 + μ a²)^a.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurlPiv
import ym.TreeLink

namespace GaugeBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open OrthSys OpHodge SiteForm LinkBox GaugeLow TreeMass RootUp HalfOb BoxShift ScalDbl CurlPiv
open PivAdd (PD pd pd_nn)
open PivFun (Is su)
open NumSys (Nm' nj)
open SU2Char (cN)

/-- the numbers with a factor on W₂ -/
theorem nums (H2 W2 W H C E K m q : Q) (W20 : ratO.le ratR.zero W2) (E0 : ratO.le ratR.zero E) (m0 : ratO.le ratR.zero m) (q0 : ratO.le ratR.zero q)
    (h1 : ratO.le H2 (ratR.mul (ratR.mul C C) (ratR.mul W2 W2))) (h2 : ratO.le (ratR.mul q W2) (ratR.mul E (ratR.mul W W))) (h3 : ratO.le (ratR.mul m (ratR.mul W W)) (ratR.mul K H)) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul m q) (ratR.mul m q)) H2) (ratR.mul (ratR.mul (ratR.mul C (ratR.mul E K)) (ratR.mul C (ratR.mul E K))) (ratR.mul H H)) := by
  have w0 := TwistGap.sq0 ratR ratO W
  have s2 := GaugeTwo.sq_le _ _ (ratO.mul_nonneg _ _ q0 W20) (ratO.mul_nonneg _ _ E0 w0) h2
  have a0 := ratO.mul_nonneg _ _ m0 w0
  have s3 := GaugeTwo.sq_le _ _ a0 (ratO.le_trans _ _ _ a0 h3) h3
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (ratR.mul m q)) (to_sub ratR ratO _ _ h1)) (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (ratR.mul m C)) (to_sub ratR ratO _ _ s2)))
    (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (ratR.mul C E)) (to_sub ratR ratO _ _ s3))) ?_
  lib_ring

/-- the sum over the components and sites of the box -/
def S4 (i j : Nat) : (Sum (Pt i × Y3 j) (Pt i × Y3 j) → Q) → Q := sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j))

theorem S4_sm (i j : Nat) : Sm (S4 i j) := sm_d (sm_p (ps_sm i) (t3_sm j)) (sm_p (ps_sm i) (t3_sm j))

/-- a numbering of the box with a tree -/
structure Tree (i j : Nat) (w0 w1 w2 w3 : Q × Q) where
  v : Nat
  b : Nat
  κ : Nat → Sum (Pt i × Y3 j) (Pt i × Y3 j)
  κ' : Sum (Pt i × Y3 j) (Pt i × Y3 j) → Nat
  σ : Nat → Nat
  t1 : Nat → Nat
  t2 : Nat → Nat
  p : Nat → Nat → Q
  hv : v + 1 = nj i (nj j (nj j (nj j 1)))
  hM : (2 + (v + v)) * 4 = (v + v) + b
  hN : Nm' (S4 i j) (2 + (v + v)) κ κ'
  hb : Nb 4 (2 + (v + v)) ((v + v) + b) σ t1 t2
  hp : ∀ φ k, k < v + v → dd' (bU i w0 j w1 w2 w3) 2 κ κ' t1 t2 φ k = ratR.add (φ k) (su k (fun l => ratR.mul (p k l) (φ l)))
  hq : ∀ k, k < v + v → (∀ φ : Nat → Q, su k (fun l => ratR.mul (p k l) (φ l)) = ratR.zero) ∨ ∃ q, q < k ∧ ∀ φ : Nat → Q, su k (fun l => ratR.mul (p k l) (φ l)) = ratR.neg (φ q)

/-- **every box has a tree** -/
theorem tree (i j : Nat) (w0 w1 w2 w3 : Q × Q) : Nonempty (Tree i j w0 w1 w2 w3) := by
  obtain ⟨v, a, b, κ, κ', σ, t1, t2, p, h1, h2, h3, h4, h5, h6, h7⟩ := TreeLink.box i j w0 w1 w2 w3
  subst h2
  exact ⟨⟨v, b, κ, κ', σ, t1, t2, p, h1, h3, h4, h5, h6, h7⟩⟩

section
variable {i j : Nat} {w0 w1 w2 w3 : Q × Q}

/-- the gauge-fixed form -/
def Tree.H (T : Tree i j w0 w1 w2 w3) (μ : Q) : (Nat → Q) → Q := Hf (S4 i j) (bU i w0 j w1 w2 w3) 2 (T.v + T.v) T.κ' T.σ μ

theorem ex (T : Tree i j w0 w1 w2 w3) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (μ : Q) (hμ : Pos ratR ratO μ) : ∃ D : PD T.b, Is T.b D (T.H μ) :=
  CurlPiv.ex (bU i w0 j w1 w2 w3) (bR i w0 j w1 w2 w3) (BoxShift.box i j w0 w1 w2 w3 h0 h1 h2 h3).1.ob 2 (T.v + T.v) T.b T.κ T.κ' T.hN T.σ T.t1 T.t2 T.hb μ hμ
end

/-- **the box doubled in time** -/
theorem twice (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hi : nj i 1 = n + n) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (m0 : ratO.le ratR.zero μ') (c0 : ratO.le ratR.zero c) (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : Tree i (j + 1) (ratR.one, ratR.zero) w1 w2 w3) (T2 : Tree (i + 1) (j + 1) (ratR.one, ratR.zero) w1 w2 w3) (hm : ratO.le (ratR.mul μ' (Cm 4 (T2.v + T2.v))) μ)
    (D : PD T.b) (hD : Is T.b D (T.H μ)) (D2 : PD T2.b) (hD2 : Is T2.b D2 (T2.H μ')) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul (PivGau.pc (ratR.mul μ μ) 2) (ratR.mul (ModeRat.k1 p) (ModeRat.k1 p))) (ratR.mul (PivGau.pc (ratR.mul μ μ) 2) (ratR.mul (ModeRat.k1 p) (ModeRat.k1 p)))) (pd T2.b D2))
      (ratR.mul (ratR.mul (ratR.mul (GaugeTwo.Ch 2 (T2.v + T2.v) μ) (ratR.mul (ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)) (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)))) (PivGau.pc (Kg 4 μ) 2)))
        (ratR.mul (GaugeTwo.Ch 2 (T2.v + T2.v) μ) (ratR.mul (ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)) (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)))) (PivGau.pc (Kg 4 μ) 2)))) (ratR.mul (pd T.b D) (pd T.b D))) := by
  have c1 := c_1
  obtain ⟨G1, _⟩ := BoxShift.box i (j + 1) (ratR.one, ratR.zero) w1 w2 w3 c1 h1 h2 h3
  obtain ⟨G2, _⟩ := BoxShift.box (i + 1) (j + 1) (ratR.one, ratR.zero) w1 w2 w3 c1 h1 h2 h3
  obtain ⟨DW, hW⟩ := wb_ex i (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c1 _ T.κ T.κ' T.hN μ hμ
  obtain ⟨DW2, hW2⟩ := wb_ex (i + 1) (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c1 _ T2.κ T2.κ' T2.hN μ hμ
  have f0 : ratO.le ratR.zero (GaussLoss.fo ratR) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ RootLow.o1 RootLow.o1) (nn_add ratR ratO _ _ RootLow.o1 RootLow.o1)
  refine nums _ (pd _ DW2) (pd _ DW) _ _ _ _ _ _ (pd_nn _ DW2 hW2.1) (ratO.mul_nonneg _ _ f0 (TwistGap.sq0 ratR ratO _)) (pc_nn _ (HomPos.pos_mul _ _ hμ hμ) 2) (TwistGap.sq0 ratR ratO _) ?_ ?_ ?_
  · exact GaugeTwo.high_box (S4_sm (i + 1) (j + 1)) (bU (i + 1) (ratR.one, ratR.zero) (j + 1) w1 w2 w3) (bR (i + 1) (ratR.one, ratR.zero) (j + 1) w1 w2 w3) G2.ob G2.cm 2 (T2.v + T2.v) T2.b T2.κ T2.κ' T2.hN T2.σ T2.t1 T2.t2 T2.hb T2.hM T2.p T2.hp T2.hq
      μ μ' hμ m0 hm DW2 hW2 D2 hD2
  · exact ScalDbl.twice i j p g n hH hT hi w1 w2 w3 h1 h2 h3 μ c hμ c0 hc _ T.κ T.κ' T.hN _ T2.κ T2.κ' T2.hN DW hW DW2 hW2
  · exact GaugeLow.low_box (S4_sm i (j + 1)) (bU i (ratR.one, ratR.zero) (j + 1) w1 w2 w3) (bR i (ratR.one, ratR.zero) (j + 1) w1 w2 w3) G1.ob G1.cm 2 (T.v + T.v) T.b T.κ T.κ' T.hN T.σ T.t1 T.t2 T.hb T.hM T.p T.hp μ hμ DW hW D hD

end GaugeBox
#print axioms GaugeBox.nums
#print axioms GaugeBox.S4_sm
#print axioms GaugeBox.tree
#print axioms GaugeBox.ex
#print axioms GaugeBox.twice
