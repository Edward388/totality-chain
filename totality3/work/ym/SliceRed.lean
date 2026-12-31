/-
  ym/SliceRed — T45, CL1-b3 (Band0, region of BandP, step 47m-13b): from the averaged kernel of the pairs to the slice without a fixed gauge.
    phi2   the square of the weight φ of the tree links is the weight of the tree for the function ψ = ((1 + re)/2)^(8 k₀)
    tfe    the trace of ym/PairTr is the trace TF of ym/TreeBox with the gauge fixed by ψ
    tlo    **the trace with the invariant sums is at most the trace with the gauge fixed**, TG ≤ TF (no factor is lost)
    red    **a bound (Σ Wa^n(p,p))² ≤ R Σ Wa^(2 n + 1)(p,p) for the pairs gives TG(n)² ≤ R TG(2 n + 1) for the slice**
  tlo is for the lower bound of the trace, against which the cut closed paths are compared.  Lean 4 core only, no axioms.
-/
import ym.PairTr

namespace SliceRed

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv LinkInv PolyMap PolyLoss
open SliceGp (Un Cf unG)
open GaugeAct (ul ga)
open TreeKer (prl prw pe)
open TreeTail (ps)
open TreeWt (Pr tw Lf kap)
open TreeBox (TF TG)
open TrunStep (Ve cof Mx)
open KerPt (fi)
open InvBox (D0 Dx)
open RotBox (Wa)
open PairTr (uu)

/-- the weight of a tree link in the closed paths -/
def ps2 (k0 : Nat) (u : Un ratR) : Q := ratR.mul (ps (k0 * 4) u) (ps (k0 * 4) u)

theorem pr_mm : ∀ (m : Nat) (f g : Nat → Q), ratR.mul (Pr m f) (Pr m g) = Pr m (fun i => ratR.mul (f i) (g i))
  | 0, _, _ => ratR.one_mul _
  | m + 1, f, g => by
    show ratR.mul (ratR.mul (f 0) (Pr m (fun i => f (i + 1)))) (ratR.mul (g 0) (Pr m (fun i => g (i + 1)))) = ratR.mul (ratR.mul (f 0) (g 0)) (Pr m (fun i => ratR.mul (f (i + 1)) (g (i + 1))))
    rw [← pr_mm m (fun i => f (i + 1)) (fun i => g (i + 1))]
    generalize Pr m (fun i => f (i + 1)) = x
    generalize Pr m (fun i => g (i + 1)) = y
    lib_ring

theorem phi2 (nl m k0 : Nat) (x : Cf ratR nl) : ratR.mul (fi nl m k0 x) (fi nl m k0 x) = tw (ps2 k0) nl m (fun i => i) x :=
  pr_mm m (fun i => ps (k0 * 4) (ul nl x i)) (fun i => ps (k0 * 4) (ul nl x i))

/-- the powers with equal weights -/
theorem pow_w {A : Type} (w w' : A → Q) (l : List A) (V : A → A → Q) (h : ∀ x, w x = w' x) : ∀ n x y, pow ratR w V l n x y = pow ratR w' V l n x y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [PowSym.pow_s, PowSym.pow_s]
    exact sm_cg ratR _ _ (fun z => by
      show ratR.mul (w z) (ratR.mul (V x z) (pow ratR w V l n z y)) = ratR.mul (w' z) (ratR.mul (V x z) (pow ratR w' V l n z y))
      rw [h, pow_w w w' l V h n z y]) l

theorem tfe (nl m k0 : Nat) (d : Q) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (W : Cf ratR nl → Cf ratR nl → Q) (n : Nat) :
    I ratR (uu nl m k0 d w1) (ln l1 nl) (fun x => pow ratR (uu nl m k0 d w1) W (ln l1 nl) n x x) = TF w1 l1 nl W (ps2 k0) m (fun i => i) d n := by
  have h : ∀ x, uu nl m k0 d w1 x = GaugePol.wf ratR (wn w1 nl) (tw (ps2 k0) nl m (fun i => i)) (fun _ => d) x := fun x => by
    show ratR.mul (wn w1 nl x) (ratR.mul (ratR.mul (fi nl m k0 x) (fi nl m k0 x)) d) = ratR.mul (wn w1 nl x) (ratR.mul (tw (ps2 k0) nl m (fun i => i) x) d)
    rw [phi2]
  exact sm_cg ratR _ _ (fun x => (congrArg (fun q => ratR.mul q _) (h x)).trans (congrArg (ratR.mul _) (pow_w _ _ (ln l1 nl) W h n x x))) (ln l1 nl)

theorem ps2_pd (k0 : Nat) : Pd (k0 * 4 + k0 * 4) (ps2 k0) := pd_mu _ _ _ _ (TreeTail.pk_pd (k0 * 4)) (TreeTail.pk_pd (k0 * 4))
theorem ps2_nn (k0 : Nat) (u : Un ratR) : ratO.le ratR.zero (ps2 k0 u) := ratO.mul_nonneg _ _ (TreeTail.ps_nn _ u) (TreeTail.ps_nn _ u)
theorem ps2_iv (k0 : Nat) (u : Un ratR) : ps2 k0 ((unG ratR).iv u) = ps2 k0 u := rfl

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (k0 : Nat) (d e : Q) (Kt : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))
variable (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → GaugeAct.Cl nl s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L P0 k0 Kt ≤ E) (e2 : nl * (D0 a b L P0 Kt * 2) ≤ E)
variable (hm : m ≤ nl) (H : ∀ i, i < m → Lf (s i) (t i) i) (d0 : ratO.le ratR.zero d) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 (ps2 k0)) m) d = ratR.one)

/-- the kernel of the slice -/
def Ws : Cf ratR nl → Cf ratR nl → Q := SliceLoss.Wt nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1

theorem dgE : m * (k0 * 4 + k0 * 4) + (0 + (D0 a b L P0 Kt + D0 a b L P0 Kt)) = Dx m a b L P0 k0 Kt := by
  unfold Dx
  generalize D0 a b L P0 Kt = x
  generalize k0 * 4 = y
  lib_nat

theorem cE (m1 : 1 ≤ m) (e1 : Dx m a b L P0 k0 Kt ≤ E) : k0 * 4 + k0 * 4 ≤ E := by
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_of_eq (dgE m a b L P0 k0 Kt)) e1)
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ m1)) (Nat.le_add_right _ _)

variable (m1 : 1 ≤ m)

include hL hP a0 b0 w0 w11 hq e1 e2 hm H d0 hd m1 in
/-- **the trace does not decrease when the gauge is fixed** -/
theorem tlo (n : Nat) : ratO.le (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) n) (TF w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (ps2 k0) m (fun i => i) d n) := by
  have hE : m * (k0 * 4 + k0 * 4) + (0 + (D0 a b L P0 Kt + D0 a b L P0 Kt)) ≤ E := Nat.le_trans (Nat.le_of_eq (dgE m a b L P0 k0 Kt)) e1
  have g2 : D0 a b L P0 Kt + D0 a b L P0 Kt ≤ E := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ 0) (Nat.le_add_left _ _)) hE
  have a2 := nn_add ratR ratO _ _ a0 a0
  have b2 := nn_add ratR ratO _ _ b0 b0
  have q := GaugeAct.slice (m + 1) nl s t (ratR.add a a) (ratR.add b b) L P0 hL hP (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt) (wn w1 nl) (ln l1 nl) E g2 (LinkInv.conf w1 l1 E hq nl) (wn w1 (m + 1)) (ln l1 (m + 1)) E e2 (wn_one w1 l1 w11 (m + 1)) (LinkInv.conf w1 l1 E hq (m + 1)) 0
  have Q1 := KerFix.w_1 nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1
  have Q2 := KerFix.w_2 nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1
  have Q3 := pn_le _ _ (Nat.le_add_right _ (D0 a b L P0 Kt)) nl _ (KerFix.w_d nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1)
  have W0 : ∀ x y, ratO.le ratR.zero (Ws nl m a b s t L P0 Kt w1 l1 x y) := fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 (m + 1)) _ (fun h => TrunStep.ve_nn nl _ _ L P0 a2 b2 Kt _ _)
  have wp := wn_nn w1 w0 nl
  have P := PathShift.pow_nn ratR ratO (wn w1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) wp W0
  have K1 := fun z => kap w1 l1 w11 (ps2 k0) (hq (ps2 k0) (pd_le _ E (cE m a b L P0 k0 Kt E m1 e1) _ (ps2_pd k0))).1 (ps2_iv k0) nl (m + 1) m s t (fun i => i) (Nat.le_succ m) (fun i hi => Nat.lt_of_lt_of_le hi hm) H d hd z
  have s0 : ∀ z : Cf ratR nl, ratO.le ratR.zero (tw (ps2 k0) nl m (fun i => i) z) := fun z => TreeBox.pr_nn m _ (fun i => ps2_nn k0 _)
  have hl := fun z => R2aAbs.leq ratR ratO _ _ (K1 z).symm
  have U := wn_one w1 l1 w11 (m + 1)
  have c := GaugePol.one_low ratR ratO (wn w1 nl) (ln l1 nl) (wn w1 (m + 1)) (ln l1 (m + 1)) (ga (m + 1) nl s t) (tw (ps2 k0) nl m (fun i => i)) (fun _ => d) wp U ratR.one hl _ (fun x => P n x x)
    (TreeBox.ivt w1 l1 E hq nl (m + 1) s t (D0 a b L P0 Kt) (k0 * 4 + k0 * 4) (ps2 k0) (ps2_pd k0) m (fun i => i) d hE (fun x => pow ratR (wn w1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x x) (TreeBox.pq_d w1 l1 nl (D0 a b L P0 Kt) (Ws nl m a b s t L P0 Kt w1 l1) Q1 Q2 Q3 n)
      (fun h z => (TreeBox.inv_l w1 l1 nl (m + 1) s t (Ws nl m a b s t L P0 Kt w1 l1) q.2.2 n h z _).trans (TreeBox.inv_r w1 l1 nl (m + 1) s t (Ws nl m a b s t L P0 Kt w1 l1) q.2.1 n h z z)))
  have f := I_mo ratR ratO (GaugePol.wf ratR (wn w1 nl) (tw (ps2 k0) nl m (fun i => i)) (fun _ => d)) (ln l1 nl) (GaugePol.wf_nn ratR ratO _ _ _ wp s0 (fun _ => d0)) _ _ (fun x =>
    GaugePol.low ratR ratO (wn w1 nl) (ln l1 nl) (wn w1 (m + 1)) (ln l1 (m + 1)) (ga (m + 1) nl s t) (tw (ps2 k0) nl m (fun i => i)) (fun _ => d) wp s0 (fun _ => d0) U ratR.one IntBox.one_nn' hl (Ws nl m a b s t L P0 Kt w1 l1) W0
      (fun j x y => TreeBox.ivt w1 l1 E hq nl (m + 1) s t (D0 a b L P0 Kt) (k0 * 4 + k0 * 4) (ps2 k0) (ps2_pd k0) m (fun i => i) d hE (fun z => ratR.mul (Ws nl m a b s t L P0 Kt w1 l1 x z) (pow ratR (wn w1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) j z y))
        (pn_mu _ _ nl _ _ (Q2 x) (TreeBox.pq_l w1 l1 nl (D0 a b L P0 Kt) (Ws nl m a b s t L P0 Kt w1 l1) Q1 y j))
        (fun h z => by
          have r := TreeBox.inv_l w1 l1 nl (m + 1) s t (Ws nl m a b s t L P0 Kt w1 l1) q.2.2 j h z y
          have r2 : Ws nl m a b s t L P0 Kt w1 l1 x (ga (m + 1) nl s t h z) = Ws nl m a b s t L P0 Kt w1 l1 x z := q.2.1 h x z
          unfold TreeBox.pq at r
          rw [r2, r])) n x x)
  rw [I_cg ratR _ _ _ _ (fun x => (congrArg (fun q => ratR.mul q _) (TreeBox.pw1 n)).trans (ratR.one_mul _))] at f
  rw [ratR.one_mul] at c
  exact ratO.le_trans _ _ _ c f

variable (hs : ∀ l, l < nl → s l < m + 1) (ht : ∀ l, l < nl → t l < m + 1) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul e i = ratR.one)

include hL hP a0 b0 w0 w11 hq e1 e2 hm H d0 hd m1 hs ht i0 hi in
/-- **from the pairs to the slice** -/
theorem red (n : Nat) (Rr : Q) (R0 : ratO.le ratR.zero Rr)
    (h : ratO.le (ratR.mul (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) n p p))
        (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) n p p)))
      (ratR.mul Rr (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) (n + n + 1) p p)))) :
    ratO.le (ratR.mul (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) n) (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) n)) (ratR.mul Rr (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (n + n + 1))) := by
  have T : ∀ n, I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) n p p) =
      ratR.mul (pe ratR e (n + 1)) (TF w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (ps2 k0) m (fun i => i) d n) := fun n =>
    (PairTr.tr nl m a b s t L P0 k0 d e Kt w1 l1 hL hP E hq e1 e2 hs ht w11 n).trans (congrArg (ratR.mul (pe ratR e (n + 1))) (tfe nl m k0 d w1 l1 (Ws nl m a b s t L P0 Kt w1 l1) n))
  rw [T, T, show n + n + 1 + 1 = (n + 1) + (n + 1) by lib_nat, TreeKer.pe_ad ratR e (n + 1) (n + 1)] at h
  have j := TreeKer.pe_iv e i hi (n + 1)
  have p := TreeKer.pe_nn i i0 (n + 1)
  have f : ratO.le (ratR.mul (TF w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (ps2 k0) m (fun i => i) d n) (TF w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (ps2 k0) m (fun i => i) d n))
      (ratR.mul Rr (TF w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (ps2 k0) m (fun i => i) d (n + n + 1))) := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p p) (to_sub ratR ratO _ _ h)) ?_
    generalize pe ratR e (n + 1) = v1 at j ⊢
    generalize pe ratR i (n + 1) = v2 at j ⊢
    generalize TF w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (ps2 k0) m (fun i => i) d n = x
    generalize TF w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (ps2 k0) m (fun i => i) d (n + n + 1) = y
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul v1 v2) (ratR.mul v1 v2)) (ratR.mul Rr y)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul v1 v2) (ratR.mul v1 v2)) (ratR.mul x x)))) ?_ (by lib_ring)
    rw [j]
    lib_ring
  exact KerFix.slice nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 hL hP (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) w0 w11 E hq (k0 * 4 + k0 * 4) (ps2 k0) (ps2_pd k0) (ps2_nn k0) (ps2_iv k0) m (fun i => i) (Nat.le_succ m)
    (fun i hi => Nat.lt_of_lt_of_le hi hm) H d d0 hd (cE m a b L P0 k0 Kt E m1 e1) (Nat.le_trans (Nat.le_of_eq (dgE m a b L P0 k0 Kt)) e1) e2 n Rr R0 f
end

end SliceRed
#print axioms SliceRed.pr_mm
#print axioms SliceRed.phi2
#print axioms SliceRed.pow_w
#print axioms SliceRed.tfe
#print axioms SliceRed.ps2_pd
#print axioms SliceRed.ps2_nn
#print axioms SliceRed.ps2_iv
#print axioms SliceRed.dgE
#print axioms SliceRed.cE
#print axioms SliceRed.tlo
#print axioms SliceRed.red
