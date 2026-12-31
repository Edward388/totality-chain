/-
  ym/CellDbl — T45, CL1-b3 (Band0, region of BandP, step 47m-15bf): the loss from the weights of cells with the doubled box itself.
  ym/CellTwo asks for the ratio of a periodic and an antiperiodic weight.  By ym/GaugeBox the box doubled in time is compared with the square of the box directly, so
  the antiperiodic weight is not needed.  P B is the Gaussian weight of the cell B on the box, R B that of the doubled configuration on the doubled box.
    pvs     the list of the pivots;  weight G n D = ∏ G(p_i)
    ratio   if G(q)² q ≤ hi on the pivots of the box, lo ≤ G(q)² q on those of the doubled box and hi^(2 b) ≤ ρ² lo^(b₂), then ∏p₂ ≤ (l/m)² (∏p)² gives **m P² ≤ ρ l R**
    dim     **b₂ + 2 = 2 b** for the numbers of the links off the trees: only two one-variable factors do not cancel
    box     both for the actual boxes, with the constants of ym/GaugeBox
    loss    Up: Z₁ ≤ c₁ Σ_B P B,  Dd: R B ≤ c₂ Z₂,  Rd: m P² ≤ l R  give **m Z₁² ≤ c₁² l c₂ M² Z₂**
  Up and Dd are hypotheses and are not proved for the lattice; the bounds on G are those of one integral over one variable.  This is a scheme and not a bound of the loss.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugeBox
import ym.PivGau
import ym.CorrAny

namespace CellDbl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd (PD pd ok pd_nn)
open BoxPiv (pick pick_t pick_f)
open GaussSum (sm)
open SU2Char (cN)
open PivGau (pr pc sp)
open NumSys (nj)
open GaugeBox (Tree)

/-! ## the pivots as a list -/

def pvs : (n : Nat) → PD n → Nat → Q
  | 0, _, _ => ratR.one
  | n + 1, D, i => pick D.1.1 (pvs n D.2 i) (Nat.decEq i n)

theorem pvs_pos : ∀ (n : Nat) (D : PD n), ok n D → ∀ i, Pos ratR ratO (pvs n D i)
  | 0, _, _, _ => HomPos.pos_ge _ (ratO.le_refl _)
  | n + 1, D, h, i => by
    unfold pvs
    cases Nat.decEq i n with
    | isTrue _ => exact h.1
    | isFalse _ => exact pvs_pos n D.2 h.2 i

theorem pvs_pr : ∀ (n : Nat) (D : PD n), pr (pvs n D) n = pd n D
  | 0, _ => rfl
  | n + 1, D => by
    show ratR.mul (pvs (n + 1) D n) (pr (pvs (n + 1) D) n) = ratR.mul D.1.1 (pd n D.2)
    have a : pvs (n + 1) D n = D.1.1 := pick_t _ _ rfl _
    rw [a, ScalRat.pr_ext (pvs (n + 1) D) (pvs n D.2) n (fun i hi => pick_f _ _ (Nat.ne_of_lt hi) _), pvs_pr n D.2]

/-- the weight of a form: the product of the one-variable sums -/
def weight (G : Q → Q) (n : Nat) (D : PD n) : Q := pr (fun i => G (pvs n D i)) n

theorem weight_nn (G : Q → Q) (G0 : ∀ q, ratO.le ratR.zero (G q)) (n : Nat) (D : PD n) : ratO.le ratR.zero (weight G n D) := PivGau.pr_nn _ (fun _ => G0 _) n

/-! ## the ratio -/

theorem nums (P R d d2 A B ρ m l : Q) (hd : Pos ratR ratO d) (R0 : ratO.le ratR.zero R) (ρ0 : ratO.le ratR.zero ρ) (l0 : ratO.le ratR.zero l)
    (h1 : ratO.le (ratR.mul (ratR.mul P P) d) A) (h2 : ratO.le B (ratR.mul (ratR.mul R R) d2)) (h3 : ratO.le (ratR.mul A A) (ratR.mul (ratR.mul ρ ρ) B))
    (h4 : ratO.le (ratR.mul (ratR.mul m m) d2) (ratR.mul (ratR.mul l l) (ratR.mul d d))) : ratO.le (ratR.mul m (ratR.mul P P)) (ratR.mul (ratR.mul ρ l) R) := by
  have s1 := GaugeTwo.sq_le _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO P) hd.1) (ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO P) hd.1) h1) h1
  have mm := TwistGap.sq0 ratR ratO m
  have rr := TwistGap.sq0 ratR ratO ρ
  refine CorrAny.of_sq _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ρ0 l0) R0) ?_
  refine B3Box.cancelN ratR ratO (ratR.mul d d) _ _ (HomPos.pos_mul _ _ hd hd) ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ mm (to_sub ratR ratO _ _ s1)) (ratO.mul_nonneg _ _ mm (to_sub ratR ratO _ _ h3)))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ mm rr) (to_sub ratR ratO _ _ h2)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ rr (TwistGap.sq0 ratR ratO R)) (to_sub ratR ratO _ _ h4)))) ?_
  lib_ring

/-- **the ratio of the weights** -/
theorem ratio (G : Q → Q) (G0 : ∀ q, ratO.le ratR.zero (G q)) (b b2 : Nat) (D : PD b) (D2 : PD b2) (hD : ok b D) (hi lo ρ m l : Q) (lo0 : ratO.le ratR.zero lo) (ρ0 : ratO.le ratR.zero ρ) (l0 : ratO.le ratR.zero l)
    (h1 : ∀ i, ratO.le (ratR.mul (ratR.mul (G (pvs b D i)) (G (pvs b D i))) (pvs b D i)) hi) (h2 : ∀ i, ratO.le lo (ratR.mul (ratR.mul (G (pvs b2 D2 i)) (G (pvs b2 D2 i))) (pvs b2 D2 i)))
    (h3 : ratO.le (ratR.mul (pc hi b) (pc hi b)) (ratR.mul (ratR.mul ρ ρ) (pc lo b2))) (h4 : ratO.le (ratR.mul (ratR.mul m m) (pd b2 D2)) (ratR.mul (ratR.mul l l) (ratR.mul (pd b D) (pd b D)))) :
    ratO.le (ratR.mul m (ratR.mul (weight G b D) (weight G b D))) (ratR.mul (ratR.mul ρ l) (weight G b2 D2)) := by
  have a := (PivGau.sp_up G (pvs b D) (fun i => (pvs_pos b D hD i).1) hi h1 b).2
  have c := PivGau.sp_dn G (pvs b2 D2) lo lo0 h2 b2
  unfold sp at a c
  rw [pvs_pr] at a c
  exact nums _ _ _ _ _ _ ρ m l (GaugeLow.pd_pos b D hD) (weight_nn G G0 b2 D2) ρ0 l0 a c h3 h4

/-! ## the boxes -/

/-- **the numbers of the links off the trees** -/
theorem dim {i j : Nat} {w0 w1 w2 w3 u0 u1 u2 u3 : Q × Q} (T : Tree i j w0 w1 w2 w3) (T2 : Tree (i + 1) j u0 u1 u2 u3) : T2.b + 2 = T.b + T.b := by
  have e : T2.v + 1 = (T.v + 1) + (T.v + 1) := by
    rw [T2.hv, T.hv]
    rfl
  have e' : T2.v = T.v + T.v + 1 := Nat.succ.inj (e.trans (by lib_nat))
  have a : T.b = 8 + (T.v + T.v) * 3 := TreeLink.ad_c (T.v + T.v) _ _ (T.hM.symm.trans (by lib_nat))
  have a2 : T2.b = 8 + (T2.v + T2.v) * 3 := TreeLink.ad_c (T2.v + T2.v) _ _ (T2.hM.symm.trans (by lib_nat))
  rw [a, a2, e']
  lib_nat

/-- the constants of ym/GaugeBox -/
def Mb (p : Nat) (μ : Q) : Q := ratR.mul (pc (ratR.mul μ μ) 2) (ratR.mul (ModeRat.k1 p) (ModeRat.k1 p))
def Lb (p a : Nat) (μ c : Q) : Q := ratR.mul (GaugeTwo.Ch 2 a μ) (ratR.mul (ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)) (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)))) (pc (GaugeLow.Kg 4 μ) 2))

theorem Lb_nn (p a : Nat) (μ c : Q) (hμ : Pos ratR ratO μ) : ratO.le ratR.zero (Lb p a μ c) := by
  have f0 : ratO.le ratR.zero (GaussLoss.fo ratR) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ RootLow.o1 RootLow.o1) (nn_add ratR ratO _ _ RootLow.o1 RootLow.o1)
  exact ratO.mul_nonneg _ _ (GaugeTwo.ch_nn 2 a μ hμ) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ f0 (TwistGap.sq0 ratR ratO _)) (GaugeLow.pc_nn _ (GaugeLow.kg_pos 4 μ hμ) 2))

/-- **the weight of the box against that of the doubled box** -/
theorem box (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hi' : nj i 1 = n + n) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (m0 : ratO.le ratR.zero μ') (c0 : ratO.le ratR.zero c) (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : Tree i (j + 1) (ratR.one, ratR.zero) w1 w2 w3) (T2 : Tree (i + 1) (j + 1) (ratR.one, ratR.zero) w1 w2 w3) (hm : ratO.le (ratR.mul μ' (TreeMass.Cm 4 (T2.v + T2.v))) μ)
    (D : PD T.b) (hD : PivFun.Is T.b D (T.H μ)) (D2 : PD T2.b) (hD2 : PivFun.Is T2.b D2 (T2.H μ'))
    (G : Q → Q) (G0 : ∀ q, ratO.le ratR.zero (G q)) (hi lo ρ : Q) (lo0 : ratO.le ratR.zero lo) (ρ0 : ratO.le ratR.zero ρ)
    (g1 : ∀ i, ratO.le (ratR.mul (ratR.mul (G (pvs T.b D i)) (G (pvs T.b D i))) (pvs T.b D i)) hi) (g2 : ∀ i, ratO.le lo (ratR.mul (ratR.mul (G (pvs T2.b D2 i)) (G (pvs T2.b D2 i))) (pvs T2.b D2 i)))
    (g3 : ratO.le (ratR.mul (pc hi T.b) (pc hi T.b)) (ratR.mul (ratR.mul ρ ρ) (pc lo T2.b))) :
    ratO.le (ratR.mul (Mb p μ) (ratR.mul (weight G T.b D) (weight G T.b D))) (ratR.mul (ratR.mul ρ (Lb p (T2.v + T2.v) μ c)) (weight G T2.b D2)) :=
  ratio G G0 T.b T2.b D D2 hD.1 hi lo ρ _ _ lo0 ρ0 (Lb_nn p _ μ c hμ) g1 g2 g3 (GaugeBox.twice i j p g n hH hT hi' w1 w2 w3 h1 h2 h3 μ μ' c hμ m0 c0 hc T T2 hm D hD D2 hD2)

/-! ## the loss -/

section
variable {A : Type} (C : List A) (P R : A → Q) (Z1 Z2 c1 c2 m l : Q)

/-- **the partition function from above by the cells** (a hypothesis for the lattice) -/
def Up : Prop := ratO.le Z1 (ratR.mul c1 (sm ratR P C))
/-- **the doubled box from below by one doubled cell** (a hypothesis for the lattice) -/
def Dd : Prop := ∀ B, B ∈ C → ratO.le (R B) (ratR.mul c2 Z2)
/-- the ratio of the weights (box) -/
def Rd : Prop := ∀ B, B ∈ C → ratO.le (ratR.mul m (ratR.mul (P B) (P B))) (ratR.mul l (R B))

/-- **the loss from the three statements** -/
theorem loss (z1 : ratO.le ratR.zero Z1) (hm : Pos ratR ratO m) (l0 : ratO.le ratR.zero l) (hU : Up C P Z1 c1) (hD : Dd C R Z2 c2) (hR : Rd C P R m l) :
    ratO.le (ratR.mul m (ratR.mul Z1 Z1)) (ratR.mul (ratR.mul (ratR.mul (ratR.mul c1 c1) (ratR.mul l c2)) (ratR.mul (cN ratR C.length) (cN ratR C.length))) Z2) := by
  have i := (SphPos.inv_pos _ hm).1
  have e : ratR.mul m (invQ m) = ratR.one := mul_invQ _ hm.2
  generalize invQ m = u at i e
  have w : ∀ B, B ∈ C → ratO.le (ratR.mul (P B) (P B)) (ratR.mul u (ratR.mul (ratR.mul l c2) Z2)) := fun B hB => by
    have a := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (hR B hB)) (ratO.mul_nonneg _ _ l0 (to_sub ratR ratO _ _ (hD B hB)))
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i a) ?_
    refine Eq.trans (b := ratR.add (ratR.mul u (ratR.mul (ratR.mul l c2) Z2)) (ratR.neg (ratR.mul (ratR.mul m u) (ratR.mul (P B) (P B))))) ?_ ?_
    · rw [e, ratR.one_mul]
    · generalize P B = x
      generalize R B = y
      lib_ring
  have s := CellTwo.sq_s P _ C w
  have t := CSGap.sq_mono ratR ratO Z1 _ z1 hU
  have v := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hm.1 (TwistGap.sq0 ratR ratO c1)) (to_sub ratR ratO _ _ s)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hm.1 (to_sub ratR ratO _ _ t)) v) ?_
  generalize cN ratR C.length = n
  generalize sm ratR P C = y
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul m u) (ratR.mul (ratR.mul (ratR.mul (ratR.mul c1 c1) (ratR.mul l c2)) (ratR.mul n n)) Z2)) (ratR.neg (ratR.mul m (ratR.mul Z1 Z1)))) ?_ ?_
  · rw [e, ratR.one_mul]
  · lib_ring
end

end CellDbl
#print axioms CellDbl.pvs_pos
#print axioms CellDbl.pvs_pr
#print axioms CellDbl.weight_nn
#print axioms CellDbl.nums
#print axioms CellDbl.ratio
#print axioms CellDbl.dim
#print axioms CellDbl.Lb_nn
#print axioms CellDbl.box
#print axioms CellDbl.loss
