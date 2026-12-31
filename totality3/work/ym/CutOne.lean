/-
  ym/CutOne — T45, CL1-b3 (Band0, region of BandP, step 47m-14b): one half of the trace with the loss of two steps only.
  ym/HalfCut bounds a closed path with one cut step by the largest value of every other step, so its condition contains a power of the number of steps.
  Here the other steps are summed: they form an open path, and open paths are compared with closed ones by ym/TrRat.
    up_s    the powers of the kernel of the slice with the gauge fixed are at most those without
    rot_s   the average over the constant rotations sums the last vertex
    inn     **Σ_q Wa^n(p, q) ≤ e^(n+1) d Σ_y Ws^n(p, y)**
    op_a    so the open paths of the pairs are at most e^(n+1) d times those of the slice
    tq_op   the closed paths with one cut step are at most (the size of the cut) times the open paths
    half    **the cut closed paths among the first i + 1 steps carry at most one half of the trace, if 2 (i + 1) δ d² E² ρ ≤ 1**,
            where TG(2 j + 1) ≤ ρ^(2^r) TG(2 J + 1), J = j + 2^r
    loss    so TG(N)² ≤ 4 ρ₀ |C| TG(2 N + 1) for the slice, from the exchange inequality in the cells C
  The condition does not contain the number of steps, if ρ does not.  The exchange inequality and the bound of the traces are hypotheses.
  Lean 4 core only, no axioms.
-/
import ym.HalfCut
import ym.TrRat

namespace CutOne

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap PolyLoss PushProd
open SliceGp (Un Cf unG cfG)
open GaugeAct (ga)
open EnBase (Cp)
open TreeKer (prl prw pe)
open TreeWt (Lf tw kap)
open TreeBox (TF TG)
open TrunStep (Ve)
open KerPt (fi Vp)
open InvBox (D0 Dx Qb)
open RotBox (Wa Ro rt)
open SliceRed (ps2 Ws ps2_pd ps2_nn ps2_iv)
open SU2Char (cN)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V U W : A → A → R)

/-- **the closed paths with one cut step against the open paths** -/
theorem tq_op (η : R) (h : ∀ x y, O.le (K.add (V x y) (K.neg (U x y))) η) (w0 : ∀ z, O.le K.zero (w z)) (W0 : ∀ x y, O.le K.zero (W x y)) (n : Nat) :
    O.le (OneAv.Tq K w l V U W n) (K.mul η (TrRat.op K w l W n)) := by
  have Pn := PathShift.pow_nn K O w W l w0 W0
  have a : O.le (OneAv.Tq K w l V U W n) (I K w l (fun y => I K w l (fun z => K.mul η (pow K w W l n z y)))) :=
    I_mo K O w l w0 _ _ (fun y => I_mo K O w l w0 _ _ (fun z => of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (h y z)) (Pn n z y)) (by
      generalize pow K w W l n z y = x1
      lib_ring)))
  refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
  rw [I_cg K w l _ _ (fun y => I_c K w l η (fun z => pow K w W l n z y)), I_c]
  exact congrArg (K.mul η) (I_sw K w l (fun y z => pow K w W l n z y))
end

/-- the numbers -/
theorem num (T η c δ ed Ex oA pq d op ρ τ F : Q) (c0 : ratO.le ratR.zero c) (δ0 : ratO.le ratR.zero δ) (e0 : ratO.le ratR.zero ed) (d0 : ratO.le ratR.zero d) (Ex0 : ratO.le ratR.zero Ex) (pq0 : ratO.le ratR.zero pq)
    (τ0 : ratO.le ratR.zero τ) (hη : η = ratR.mul δ (ratR.mul (ratR.mul ed d) Ex)) (h1 : ratO.le T (ratR.mul η oA)) (h2 : ratO.le oA (ratR.mul (ratR.mul pq d) op)) (h3 : ratO.le op (ratR.mul Ex (ratR.mul ρ τ)))
    (h4 : ratO.le τ F) (h : ratO.le (ratR.mul (ratR.mul (ratR.add c c) δ) (ratR.mul (ratR.mul d d) (ratR.mul (ratR.mul Ex Ex) ρ))) ratR.one) :
    ratO.le (ratR.add (ratR.mul c T) (ratR.mul c T)) (ratR.mul (ratR.mul ed pq) F) := by
  subst hη
  have two : ratO.le ratR.zero (ratR.add c c) := nn_add ratR ratO _ _ c0 c0
  have ep := ratO.mul_nonneg _ _ e0 pq0
  have η0 := ratO.mul_nonneg _ _ δ0 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e0 d0) Ex0)
  have a1 := ratO.mul_nonneg _ _ two (to_sub ratR ratO _ _ h1)
  have a2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two η0) (to_sub ratR ratO _ _ h2)
  have a3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two η0) (ratO.mul_nonneg _ _ pq0 d0)) (to_sub ratR ratO _ _ h3)
  have a4 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ep τ0) (to_sub ratR ratO _ _ h)
  have a5 := ratO.mul_nonneg _ _ ep (to_sub ratR ratO _ _ h4)
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a1 a2) (nn_add ratR ratO _ _ a3 a4)) a5) (by lib_ring)

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (k0 : Nat) (d e : Q) (Kt : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))
variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (d0 : ratO.le ratR.zero d) (e0 : ratO.le ratR.zero e)
variable (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → GaugeAct.Cl nl s t p)
variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L P0 k0 Kt ≤ E) (e2 : nl * (D0 a b L P0 Kt * 2) ≤ E)
variable (hm : m ≤ nl) (H : ∀ i, i < m → Lf (s i) (t i) i) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 (ps2 k0)) m) d = ratR.one) (m1 : 1 ≤ m)
variable (hs : ∀ l, l < nl → s l < m + 1) (ht : ∀ l, l < nl → t l < m + 1)

include a0 b0 w0 in
theorem ws_nn (x y : Cf ratR nl) : ratO.le ratR.zero (Ws nl m a b s t L P0 Kt w1 l1 x y) :=
  I_nn ratR ratO _ _ (wn_nn w1 w0 (m + 1)) _ (fun h => TrunStep.ve_nn nl _ _ L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) Kt _ _)

theorem uu_wf (x : Cf ratR nl) : PairTr.uu nl m k0 d w1 x = GaugePol.wf ratR (wn w1 nl) (tw (ps2 k0) nl m (fun i => i)) (fun _ => d) x := by
  show ratR.mul (wn w1 nl x) (ratR.mul (ratR.mul (fi nl m k0 x) (fi nl m k0 x)) d) = ratR.mul (wn w1 nl x) (ratR.mul (tw (ps2 k0) nl m (fun i => i) x) d)
  rw [SliceRed.phi2]

include hL hP a0 b0 w0 w11 hq e1 e2 hm H d0 hd m1 in
/-- **the powers with the gauge fixed** -/
theorem up_s (n : Nat) (x y : Cf ratR nl) : ratO.le (pow ratR (PairTr.uu nl m k0 d w1) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x y) (pow ratR (wn w1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x y) := by
  rw [SliceRed.pow_w _ _ (ln l1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (uu_wf nl m k0 d w1) n x y]
  have hE : m * (k0 * 4 + k0 * 4) + (0 + (D0 a b L P0 Kt + D0 a b L P0 Kt)) ≤ E := Nat.le_trans (Nat.le_of_eq (SliceRed.dgE m a b L P0 k0 Kt)) e1
  have g2 : D0 a b L P0 Kt + D0 a b L P0 Kt ≤ E := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ 0) (Nat.le_add_left _ _)) hE
  have q := GaugeAct.slice (m + 1) nl s t (ratR.add a a) (ratR.add b b) L P0 hL hP (TrunStep.cof (TrunStep.Mx (ratR.add a a) (ratR.add b b) L P0) Kt) (wn w1 nl) (ln l1 nl) E g2 (LinkInv.conf w1 l1 E hq nl) (wn w1 (m + 1)) (ln l1 (m + 1)) E e2 (wn_one w1 l1 w11 (m + 1)) (LinkInv.conf w1 l1 E hq (m + 1)) 0
  have Q1 := KerFix.w_1 nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1
  have Q2 := KerFix.w_2 nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1
  have W0 := ws_nn nl m a b s t L P0 Kt w1 l1 a0 b0 w0
  have wp := wn_nn w1 w0 nl
  have K1 := fun z => kap w1 l1 w11 (ps2 k0) (hq (ps2 k0) (pd_le _ E (SliceRed.cE m a b L P0 k0 Kt E m1 e1) _ (ps2_pd k0))).1 (ps2_iv k0) nl (m + 1) m s t (fun i => i) (Nat.le_succ m) (fun i hi => Nat.lt_of_lt_of_le hi hm) H d hd z
  have s0 : ∀ z : Cf ratR nl, ratO.le ratR.zero (tw (ps2 k0) nl m (fun i => i) z) := fun z => TreeBox.pr_nn m _ (fun i => ps2_nn k0 _)
  have hu := fun z => R2aAbs.leq ratR ratO _ _ (K1 z)
  exact GaugePol.up ratR ratO (wn w1 nl) (ln l1 nl) (wn w1 (m + 1)) (ln l1 (m + 1)) (ga (m + 1) nl s t) (tw (ps2 k0) nl m (fun i => i)) (fun _ => d) wp s0 (fun _ => d0) (wn_one w1 l1 w11 (m + 1)) hu (Ws nl m a b s t L P0 Kt w1 l1) W0
    (fun j x y => TreeBox.ivt w1 l1 E hq nl (m + 1) s t (D0 a b L P0 Kt) (k0 * 4 + k0 * 4) (ps2 k0) (ps2_pd k0) m (fun i => i) d hE (fun z => ratR.mul (Ws nl m a b s t L P0 Kt w1 l1 x z) (pow ratR (wn w1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) j z y))
      (pn_mu _ _ nl _ _ (Q2 x) (TreeBox.pq_l w1 l1 nl (D0 a b L P0 Kt) (Ws nl m a b s t L P0 Kt w1 l1) Q1 y j))
      (fun h z => by
        have r := TreeBox.inv_l w1 l1 nl (m + 1) s t (Ws nl m a b s t L P0 Kt w1 l1) q.2.2 j h z y
        have r2 : Ws nl m a b s t L P0 Kt w1 l1 x (ga (m + 1) nl s t h z) = Ws nl m a b s t L P0 Kt w1 l1 x z := q.2.1 h x z
        unfold TreeBox.pq at r
        rw [r2, r])) n x y

include hL hP w11 hq e1 e2 hs ht in
/-- **the last vertex** -/
theorem rot_s (n : Nat) (x y : Cf ratR nl) : I ratR (wn w1 1) (ln l1 1) (fun k => pow ratR (PairTr.uu nl m k0 d w1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x (rt nl k y)) = pow ratR (PairTr.uu nl m k0 d w1) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x y := by
  have u1 := LargeCut.av_c ratR (wn w1 1) (ln l1 1) (wn_one w1 l1 w11 1)
  refine Eq.trans ?_ (PairTr.pow_c (PairTr.uu nl m k0 d w1) (ln l1 nl) _ _ (PairTr.fw nl m a b s t L P0 Kt w1 l1 E hq e2 hs ht) n x y)
  exact (RootEnd.ends ratR (PairTr.uu nl m k0 d w1) (ln l1 nl) (wn w1 1) (ln l1 1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (rt nl) (cfG ratR 1).mu (PairTr.hV nl m a b s t L P0 Kt w1 l1 hL hP E hq e2) (PairTr.hG nl)
    (PairTr.hI nl m a b s t L P0 k0 d Kt w1 l1 E hq e1) (PairTr.hJ nl m a b s t L P0 k0 d Kt w1 l1 E hq e2) u1 n x y).symm

include hq e2 in
/-- the last point with a rotation, the time links summed -/
theorem kk_s (n : Nat) (p : Cp nl m) (k : Cf ratR 1) :
    I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun q => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k q)) =
      I ratR (wn w1 nl) (ln l1 nl) (fun x => ratR.mul (ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (ratR.mul (fi nl m k0 p.2) (fi nl m k0 x))) (pow ratR (PairTr.uu nl m k0 d w1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n p.2 (rt nl k x))) := by
  refine (TreeKer.prI ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (fun q => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k q)) (ln l1 m)).trans ?_
  refine (OrbitCell.sw2 ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fun h x => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k (h, x)))).trans ?_
  refine I_cg ratR (wn w1 nl) (ln l1 nl) _ _ (fun x => ?_)
  rw [← PairTr.avh nl m a b s t L P0 k0 d Kt w1 l1 E hq e2 k n p.2 (rt nl k x), ← I_c]
  refine I_cg ratR (wn w1 m) (ln l1 m) _ _ (fun h => ?_)
  refine (TreeKer.pw_v ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fi nl m k0) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d e n p (Ro nl m k (h, x))).trans ?_
  show ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (ratR.mul (ratR.mul (fi nl m k0 p.2) (fi nl m k0 (rt nl k x))) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n p.2 (rt nl k x) (rt m k h))) = _
  rw [RotBox.fi_rt]
  exact (ratR.mul_assoc _ _ _).symm

include a0 b0 w0 w11 d0 e0 hL hP hq e1 e2 hm H hd m1 hs ht in
/-- **the open paths from one point** -/
theorem inn (n : Nat) (p : Cp nl m) :
    ratO.le (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun q => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) n p q))
      (ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (I ratR (wn w1 nl) (ln l1 nl) (fun y => pow ratR (wn w1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n p.2 y))) := by
  have u1 := LargeCut.av_c ratR (wn w1 1) (ln l1 1) (wn_one w1 l1 w11 1)
  have c0 : ratO.le ratR.zero (ratR.mul (pe ratR e (n + 1)) d) := ratO.mul_nonneg _ _ (TreeKer.pe_nn e e0 _) d0
  have wn0 := wn_nn w1 w0 nl
  have uu0 : ∀ z, ratO.le ratR.zero (PairTr.uu nl m k0 d w1 z) := fun z =>
    ratO.mul_nonneg _ _ (wn0 z) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (CutWt.fi_1 nl m k0 z).1 (CutWt.fi_1 nl m k0 z).1) d0)
  have wm0 : ∀ x y, ratO.le ratR.zero (PairTr.Wm nl m a b s t L P0 Kt w1 l1 x y) := fun x y =>
    I_nn ratR ratO _ _ (wn_nn w1 w0 m) _ (fun h => TrunStep.ve_nn nl _ _ L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) Kt _ _)
  have P0' := PathShift.pow_nn ratR ratO (PairTr.uu nl m k0 d w1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) uu0 wm0 n
  have s1 : ∀ q : Cp nl m, pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) n p q = I ratR (wn w1 1) (ln l1 1) (fun k => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k q)) := fun q =>
    RootEnd.ends ratR _ _ (wn w1 1) (ln l1 1) (Vp nl m a b s t L P0 k0 d e Kt) (Ro nl m) (cfG ratR 1).mu (RotBox.hV nl m a b s t L P0 k0 d e Kt hL hP) (RotBox.hG nl m) (RotBox.hI nl m a b s t L P0 k0 d e Kt w1 l1 E hq e1 e2)
      (RotBox.hJ nl m a b s t L P0 k0 d e Kt w1 l1 E hq e2) u1 n p q
  rw [I_cg ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) _ _ s1]
  rw [← OrbitCell.sw2 ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (wn w1 1) (ln l1 1) (fun k q => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k q))]
  rw [I_cg ratR (wn w1 1) (ln l1 1) _ _ (kk_s nl m a b s t L P0 k0 d e Kt w1 l1 E hq e2 n p)]
  have b1 : ∀ k x, ratO.le (ratR.mul (ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (ratR.mul (fi nl m k0 p.2) (fi nl m k0 x))) (pow ratR (PairTr.uu nl m k0 d w1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n p.2 (rt nl k x)))
      (ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (pow ratR (PairTr.uu nl m k0 d w1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n p.2 (rt nl k x))) := fun k x => by
    have fx := CutWt.fi_1 nl m k0 p.2
    have fy := CutWt.fi_1 nl m k0 x
    have f2 : ratO.le (ratR.mul (fi nl m k0 p.2) (fi nl m k0 x)) ratR.one :=
      ratO.le_trans _ _ _ (TwGroup.mul2 ratR ratO _ _ _ _ fx.1 fy.1 fx.2 fy.2) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _))
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ f2)) (P0' p.2 (rt nl k x))) ?_
    generalize pow ratR (PairTr.uu nl m k0 d w1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n p.2 (rt nl k x) = y1
    generalize ratR.mul (fi nl m k0 p.2) (fi nl m k0 x) = y2
    generalize ratR.mul (pe ratR e (n + 1)) d = y3
    lib_ring
  refine ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w1 w0 1) _ _ (fun k => I_mo ratR ratO _ (ln l1 nl) wn0 _ _ (b1 k))) ?_
  rw [OrbitCell.sw2 ratR (wn w1 nl) (ln l1 nl) (wn w1 1) (ln l1 1) (fun k x => ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (pow ratR (PairTr.uu nl m k0 d w1) (PairTr.Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n p.2 (rt nl k x)))]
  rw [← I_c]
  refine I_mo ratR ratO _ (ln l1 nl) wn0 _ _ (fun x => ?_)
  rw [I_c, rot_s nl m a b s t L P0 k0 d Kt w1 l1 w11 hL hP E hq e1 e2 hs ht n p.2 x]
  exact CutWt.ml _ _ _ c0 (up_s nl m a b s t L P0 k0 d Kt w1 l1 a0 b0 w0 w11 d0 hL hP E hq e1 e2 hm H hd m1 n p.2 x)

variable (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 nl) (wn w1 m) z))

include a0 b0 w0 w11 d0 e0 hL hP hq e1 e2 hm H hd m1 hs ht wp in
/-- **the open paths** -/
theorem op_a (n : Nat) : ratO.le (TrRat.op ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) n) (ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (TrRat.op ratR (wn w1 nl) (ln l1 nl) (Ws nl m a b s t L P0 Kt w1 l1) n)) := by
  refine ratO.le_trans _ _ _ (I_mo ratR ratO (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) wp _ _ (inn nl m a b s t L P0 k0 d e Kt w1 l1 a0 b0 w0 w11 d0 e0 hL hP E hq e1 e2 hm H hd m1 hs ht n)) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [I_c]
  refine congrArg (ratR.mul _) ?_
  refine (TreeKer.prI ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (fun p => I ratR (wn w1 nl) (ln l1 nl) (fun y => pow ratR (wn w1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n p.2 y)) (ln l1 m)).trans ?_
  exact LargeCut.av_c ratR (wn w1 m) (ln l1 m) (wn_one w1 l1 w11 m) (TrRat.op ratR (wn w1 nl) (ln l1 nl) (Ws nl m a b s t L P0 Kt w1 l1) n)

variable (Ex : Q) (hE : ∀ x y : Cf ratR nl, ratO.le (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x y) Ex) (Ex0 : ratO.le ratR.zero Ex) (e3 : 12 * D0 a b L P0 Kt ≤ E)
variable (U : Cp nl m → Cp nl m → Q) (δ : Q) (δ0 : ratO.le ratR.zero δ) (hU : ∀ x y, ratO.le (ratR.add (Vp nl m a b s t L P0 k0 d e Kt x y) (ratR.neg (U x y))) (ratR.mul δ (ratR.mul (ratR.mul e d) Ex)))
variable (i n j r er : Nat) (hr : r + 1 = 2 ^ er) (hN : i + n = j + r + 1 + (j + r + 1)) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (T0 : TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (j + r + 1 + (j + r + 1) + 1) ≠ ratR.zero)
  (hT : ratO.le (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (j + j + 1)) (ratR.mul (SemiConv.pw ratR ρ (r + 1)) (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (j + r + 1 + (j + r + 1) + 1))))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add (cN ratR (i + 1)) (cN ratR (i + 1))) δ) (ratR.mul (ratR.mul d d) (ratR.mul (ratR.mul Ex Ex) ρ))) ratR.one)

include a0 b0 w0 w11 hL hP hq e2 e3 hE Ex0 hr ρ0 T0 hT in
/-- **the open paths of the slice against its trace** -/
theorem op_g : ratO.le (TrRat.op ratR (wn w1 nl) (ln l1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (j + r + 1 + (j + r + 1))) (ratR.mul Ex (ratR.mul ρ (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (j + r + 1 + (j + r + 1) + 1)))) := by
  have sW : ∀ x y, Ws nl m a b s t L P0 Kt w1 l1 x y = Ws nl m a b s t L P0 Kt w1 l1 y x :=
    (SliceLoss.sm_pd nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 hL hP (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) Kt w1 l1 w0 w11 E hq e3 e2 0).1
  have WK : ∀ x y, ratO.le (Ws nl m a b s t L P0 Kt w1 l1 x y) Ex := fun x y =>
    ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w1 w0 (m + 1)) _ (fun _ => Ex) (fun h => hE x _)) (R2aAbs.leq ratR ratO _ _ (LargeCut.av_c ratR _ _ (wn_one w1 l1 w11 (m + 1)) _))
  exact TrRat.open_le ratR ratO rtQ IntBox.one_nn' (wn w1 nl) (wn_nn w1 w0 nl) (ln l1 nl) (Ws nl m a b s t L P0 Kt w1 l1) sW (ws_nn nl m a b s t L P0 Kt w1 l1 a0 b0 w0) (wn_one w1 l1 w11 nl) Ex Ex0 WK j r er hr T0 ρ ρ0 hT

include a0 b0 w0 w11 d0 e0 hE hL hP hq e1 e2 e3 hm H hd m1 hs ht wp δ0 hU Ex0 hr hN ρ0 T0 hT hδ in
/-- **the cut closed paths against the trace** -/
theorem half : ratO.le (ratR.add (ratR.mul (cN ratR (i + 1)) (OneAv.Tq ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (i + n)))
      (ratR.mul (cN ratR (i + 1)) (OneAv.Tq ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (i + n))))
    (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) (i + n + 1) p p)) := by
  have Wn := HalfCut.wa_nn nl m a b s t L P0 k0 d e Kt w1 l1 a0 b0 w0 d0 e0
  have h1 := tq_op ratR ratO (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) _ hU wp Wn (i + n)
  have h2 := op_a nl m a b s t L P0 k0 d e Kt w1 l1 a0 b0 w0 w11 d0 e0 hL hP E hq e1 e2 hm H hd m1 hs ht wp (i + n)
  have h3 : ratO.le (TrRat.op ratR (wn w1 nl) (ln l1 nl) (Ws nl m a b s t L P0 Kt w1 l1) (i + n)) (ratR.mul Ex (ratR.mul ρ (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)))) := by
    rw [hN]
    exact op_g nl m a b s t L P0 Kt w1 l1 a0 b0 w0 w11 hL hP E hq e2 Ex hE Ex0 e3 j r er hr ρ ρ0 T0 hT
  have G0 : ratO.le ratR.zero (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)) :=
    I_nn ratR ratO _ _ (wn_nn w1 w0 nl) _ (fun x => PathShift.pow_nn ratR ratO _ _ _ (wn_nn w1 w0 nl) (ws_nn nl m a b s t L P0 Kt w1 l1 a0 b0 w0) (i + n + 1) x x)
  have F := SliceRed.tlo nl m a b s t L P0 k0 d Kt w1 l1 hL hP a0 b0 w0 w11 E hq e1 e2 hm H d0 hd m1 (i + n + 1)
  rw [PairTr.tr nl m a b s t L P0 k0 d e Kt w1 l1 hL hP E hq e1 e2 hs ht w11 (i + n + 1)]
  refine ratO.le_trans _ _ _ (num _ _ (cN ratR (i + 1)) δ e Ex _ (pe ratR e (i + n + 1)) d _ ρ _ _ (B2Box.cN_nn ratR ratO (GaussPos.one_nn ratR ratO) _) δ0 e0 d0 Ex0 (TreeKer.pe_nn e e0 _) G0 rfl h1 h2 h3 F hδ) ?_
  exact R2aAbs.leq ratR ratO _ _ (congrArg (ratR.mul (pe ratR e (i + n + 1 + 1))) (SliceRed.tfe nl m k0 d w1 l1 (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)).symm)

variable (jj : Q) (j0 : ratO.le ratR.zero jj) (hj : ratR.mul e jj = ratR.one) (U0 : ∀ x y, ratO.le ratR.zero (U x y)) (UV : ∀ x y, ratO.le (U x y) (Vp nl m a b s t L P0 k0 d e Kt x y))
variable (C : List (List (Cp nl m))) (hC : ∀ f : Cp nl m → Q, sm ratR f (BoxModes.li (fun c => c) C) = sm ratR f (prl (ln l1 nl) (ln l1 m))) (ρ1 : Q) (ρ10 : ratO.le ratR.zero ρ1)
  (Hw : OneWay.Ow ratR ratO C (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) U (prl (ln l1 nl) (ln l1 m)) i) (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) i) ρ1)

include a0 b0 w0 w11 d0 e0 hE hL hP hq e1 e2 e3 hm H hd m1 hs ht wp δ0 hU Ex0 hr hN ρ0 T0 hT hδ j0 hj U0 UV hC ρ10 Hw in
/-- **the loss of the slice from the exchange in the cells** -/
theorem loss : ratO.le (ratR.mul (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)) (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1)))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) ρ1) (cN ratR C.length)) (TG w1 l1 nl (Ws nl m a b s t L P0 Kt w1 l1) (i + n + 1 + (i + n + 1) + 1))) := by
  have h1 := GaussPos.one_nn ratR ratO
  have h2 := nn_add ratR ratO _ _ h1 h1
  refine SliceRed.red nl m a b s t L P0 k0 d e Kt w1 l1 hL hP a0 b0 w0 w11 E hq e1 e2 hm H d0 hd m1 hs ht jj j0 hj (i + n + 1) _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ h2 h2) ρ10) (B2Box.cN_nn ratR ratO h1 _)) ?_
  exact RotBox.box nl m a b s t L P0 k0 d e Kt hL hP w1 l1 E hq e1 e2 w0 w11 U U0 UV wp i n C hC ρ1 ρ10 Hw
    (half nl m a b s t L P0 k0 d e Kt w1 l1 a0 b0 w0 w11 d0 e0 hL hP E hq e1 e2 hm H hd m1 hs ht wp Ex hE Ex0 e3 U δ δ0 hU i n j r er hr hN ρ ρ0 T0 hT hδ)
end

end CutOne
#print axioms CutOne.tq_op
#print axioms CutOne.num
#print axioms CutOne.ws_nn
#print axioms CutOne.uu_wf
#print axioms CutOne.up_s
#print axioms CutOne.rot_s
#print axioms CutOne.kk_s
#print axioms CutOne.inn
#print axioms CutOne.op_a
#print axioms CutOne.op_g
#print axioms CutOne.half
#print axioms CutOne.loss
