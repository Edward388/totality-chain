/-
  ym/PairTr — T45, CL1-b3 (Band0, region of BandP, step 47m-13a): the trace of the averaged kernel of the pairs is the trace of the slice with the gauge fixed.
  Wa is the kernel of the pairs (time links, slice) with the root fixed, averaged over the constant rotations (ym/RotBox); Wt is the kernel of the slice with
  the time links at all m + 1 vertices summed, and the weight of the slice is φ² d, φ the weight of the tree links.
    avh     the last time links may be rotated under the sum
    trk     the trace of the powers of the kernel with the root fixed, with a rotation at the end
    fw      the average over the rotations of the kernel with m vertices summed is the kernel with m + 1 vertices summed
    tr      **Σ_p Wa^n(p, p) = e^(n+1) Σ_x φ(x)² d Wt^n(x, x)**
  With this the loss bound of RotBox.box is a loss bound of the slice with the gauge fixed.  The sums are finite and exact up to a degree E.
  Lean 4 core only, no axioms.
-/
import ym.RotBox
import ym.RootAvg

namespace PairTr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open RectStokes (qm_assoc qc_qm)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap JointPoly PolyLoss PushProd
open SliceGp (Un Cf vl unG cfG)
open GaugeAct (ga qm_ga jn_ax)
open EnBase (Cp)
open TreeKer (prl prw pe)
open TrunStep (Ve cof Mx)
open KerPt (fi Vp)
open InvBox (D0 Qb Dx)
open RootEnd (Av)
open RotBox (rt Ro Wa)
open RootAvg (fil shr)

/-- the powers of equal kernels -/
theorem pow_c {A : Type} (w : A → Q) (l : List A) (V V' : A → A → Q) (h : ∀ x y, V x y = V' x y) : ∀ n x y, pow ratR w V l n x y = pow ratR w V' l n x y
  | 0, x, y => h x y
  | n + 1, x, y => by
    rw [PowSym.pow_s, PowSym.pow_s]
    exact I_cg ratR w l _ _ (fun z => by rw [h, pow_c w l V V' h n z y])

/-- the transformation with the value 1 at the root -/
theorem filv : ∀ (m : Nat) (k : Cf ratR m) (j : Nat), j < m + 1 → vl ratR (m + 1) (fil m k (unG ratR).on) j = vl ratR m k j
  | 0, _, 0, _ => rfl
  | 0, _, j + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)
  | _ + 1, _, 0, _ => rfl
  | m + 1, k, j + 1, h => filv m k.2 j (Nat.lt_of_succ_lt_succ h)

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (k0 : Nat) (d e : Q) (Kt : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))
variable (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → GaugeAct.Cl nl s t p)
variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L P0 k0 Kt ≤ E) (e2 : nl * (D0 a b L P0 Kt * 2) ≤ E)

/-- the kernel of the slice with the time links at m vertices summed -/
def Wm : Cf ratR nl → Cf ratR nl → Q := SliceLoss.Wt nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1
/-- the weight of the slice -/
def uu : Cf ratR nl → Q := TreeKer.u ratR (wn w1 nl) (fi nl m k0) d

/-- the powers as polynomials of the last time links -/
theorem qn_hh (y : Cf ratR nl) : ∀ n x, PN (nl * (D0 a b L P0 Kt * 2)) m (fun h => Qb nl m a b s t L P0 k0 d Kt w1 l1 n x y h)
  | 0, x => jn_qm (D0 a b L P0 Kt) 2 nl _ (jn_po 4 nl _ (jn_ax nl (ratR.add a a) (ratR.add b b) L P0 x) (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt)) m _ (qm_ga m nl s t y)
  | n + 1, x => pn_sm _ _ (ln l1 nl) m (fun h z => ratR.mul (SliceLoss.Wt nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 x z) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n z y h))
      (fun z => pn_sc _ m (SliceLoss.Wt nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 x z) (fun h => Qb nl m a b s t L P0 k0 d Kt w1 l1 n z y h) (qn_hh y n z))

include hq e2 in
/-- **the last time links rotated** -/
theorem avh (k : Cf ratR 1) (n : Nat) (x y : Cf ratR nl) :
    I ratR (wn w1 m) (ln l1 m) (fun h => Qb nl m a b s t L P0 k0 d Kt w1 l1 n x y (rt m k h)) = pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x y :=
  (GaugeAct.inv_ga 1 m E (wn w1 m) (ln l1 m) (conf w1 l1 E hq m) (fun _ => 0) (fun _ => 0) k (fun h => Qb nl m a b s t L P0 k0 d Kt w1 l1 n x y h) (pn_le _ E e2 m _ (qn_hh nl m a b s t L P0 k0 d Kt w1 l1 y n x))).trans
    (TreeKer.qn_av ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fi nl m k0) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d n x y)

include hq e2 in
/-- **the trace with a rotation at the end** -/
theorem trk (k : Cf ratR 1) (n : Nat) :
    I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k p)) =
      ratR.mul (pe ratR e (n + 1)) (I ratR (uu nl m k0 d w1) (ln l1 nl) (fun x => pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x (rt nl k x))) := by
  rw [TreeKer.prI]
  have t1 : ∀ h, I ratR (wn w1 nl) (ln l1 nl) (fun x => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n (h, x) (Ro nl m k (h, x))) =
      I ratR (uu nl m k0 d w1) (ln l1 nl) (fun x => ratR.mul (pe ratR e (n + 1)) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl k x) (rt m k h))) := fun h => sm_cg ratR _ _ (fun x => by
    refine (congrArg (ratR.mul (wn w1 nl x)) (TreeKer.pw_v ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fi nl m k0) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d e n (h, x) (Ro nl m k (h, x)))).trans ?_
    show ratR.mul (wn w1 nl x) (ratR.mul (ratR.mul (pe ratR e (n + 1)) d) (ratR.mul (ratR.mul (fi nl m k0 x) (fi nl m k0 (rt nl k x))) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl k x) (rt m k h)))) =
      ratR.mul (ratR.mul (wn w1 nl x) (ratR.mul (ratR.mul (fi nl m k0 x) (fi nl m k0 x)) d)) (ratR.mul (pe ratR e (n + 1)) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl k x) (rt m k h)))
    rw [RotBox.fi_rt]
    generalize Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl k x) (rt m k h) = y1
    generalize pe ratR e (n + 1) = y2
    generalize wn w1 nl x = y3
    generalize fi nl m k0 x = y4
    lib_ring) (ln l1 nl)
  refine (I_cg ratR (wn w1 m) (ln l1 m) _ _ t1).trans ?_
  refine (OrbitCell.sw2 ratR (uu nl m k0 d w1) (ln l1 nl) (wn w1 m) (ln l1 m) (fun h x => ratR.mul (pe ratR e (n + 1)) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl k x) (rt m k h)))).trans ?_
  rw [← I_c]
  refine I_cg ratR _ _ _ _ (fun x => ?_)
  rw [I_c, avh nl m a b s t L P0 k0 d Kt w1 l1 E hq e2 k n x (rt nl k x)]

/-! ## the slice -/

theorem hG (g h : Cf ratR 1) (y : Cf ratR nl) : rt nl g (rt nl h y) = rt nl ((cfG ratR 1).mu g h) y := GaugeAct.ga_mu 1 nl _ _ g h y

include hL hP hq e2 in
theorem hV (g : Cf ratR 1) (x y : Cf ratR nl) : Wm nl m a b s t L P0 Kt w1 l1 (rt nl g x) (rt nl g y) = Wm nl m a b s t L P0 Kt w1 l1 x y := by
  have i := GaugeAct.inv_ga 1 m E (wn w1 m) (ln l1 m) (conf w1 l1 E hq m) (fun _ => 0) (fun _ => 0) g (fun h => Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt (rt nl g x) (ga m nl s t h (rt nl g y))) (pn_le _ E e2 m _ (qn_hh nl m a b s t L P0 0 ratR.one Kt w1 l1 (rt nl g y) 0 (rt nl g x)))
  refine Eq.trans i.symm (I_cg ratR (wn w1 m) (ln l1 m) _ _ (fun h => ?_))
  show Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt (rt nl g x) (ga m nl s t (rt m g h) (rt nl g y)) = Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x (ga m nl s t h y)
  rw [RotBox.ga_rt, RotBox.ve_rt nl a b s t L P0 Kt hL hP]

/-- the powers of the kernel of the slice as polynomials of the first slice -/
theorem pw_x (n : Nat) (y : Cf ratR nl) : PN (D0 a b L P0 Kt) nl (fun z => pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n z y) :=
  pn_cg _ nl (fun z => I ratR (wn w1 m) (ln l1 m) (fun h => Qb nl m a b s t L P0 k0 d Kt w1 l1 n z y h)) _
    (fun z => (TreeKer.qn_av ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fi nl m k0) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d n z y).symm)
    (pn_sm _ _ (ln l1 m) nl (fun z h => Qb nl m a b s t L P0 k0 d Kt w1 l1 n z y h) (fun h => InvBox.qn_x nl m a b s t L P0 k0 d Kt w1 l1 y h n))

include hq e1 in
theorem hI (n : Nat) (g : Cf ratR 1) (x y : Cf ratR nl) :
    I ratR (uu nl m k0 d w1) (ln l1 nl) (fun z => ratR.mul (Wm nl m a b s t L P0 Kt w1 l1 x (rt nl g z)) (pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n (rt nl g z) y)) =
      I ratR (uu nl m k0 d w1) (ln l1 nl) (fun z => ratR.mul (Wm nl m a b s t L P0 Kt w1 l1 x z) (pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n z y)) := by
  have p : PN (Dx m a b L P0 k0 Kt) nl (fun z => ratR.mul d (ratR.mul (ratR.mul (fi nl m k0 z) (Wm nl m a b s t L P0 Kt w1 l1 x z)) (ratR.mul (fi nl m k0 z) (pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n z y)))) :=
    pn_sc _ nl d _ (pn_mu _ _ nl _ _ (pn_mu _ _ nl _ _ (InvBox.fi_p nl m k0) (KerFix.w_2 nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 x)) (pn_mu _ _ nl _ _ (InvBox.fi_p nl m k0) (pw_x nl m a b s t L P0 k0 d Kt w1 l1 n y)))
  have q : ∀ (z z' : Cf ratR nl), fi nl m k0 z = fi nl m k0 z' → ∀ v v' : Q, ratR.mul (uu nl m k0 d w1 z) (ratR.mul v v') = ratR.mul (wn w1 nl z) (ratR.mul d (ratR.mul (ratR.mul (fi nl m k0 z') v) (ratR.mul (fi nl m k0 z') v'))) := fun z z' hz v v' => by
    show ratR.mul (ratR.mul (wn w1 nl z) (ratR.mul (ratR.mul (fi nl m k0 z) (fi nl m k0 z)) d)) (ratR.mul v v') = _
    rw [hz]
    generalize fi nl m k0 z' = y1
    generalize wn w1 nl z = y2
    lib_ring
  refine (sm_cg ratR _ _ (fun z => q z (rt nl g z) (RotBox.fi_rt nl m k0 g z).symm _ _) (ln l1 nl)).trans (Eq.trans ?_ (sm_cg ratR _ _ (fun z => q z z rfl _ _) (ln l1 nl)).symm)
  exact GaugeAct.inv_ga 1 nl E (wn w1 nl) (ln l1 nl) (conf w1 l1 E hq nl) (fun _ => 0) (fun _ => 0) g _ (pn_le _ E e1 nl _ p)

include hq e2 in
theorem hJ (n : Nat) (g : Cf ratR 1) (x y : Cf ratR nl) :
    I ratR (wn w1 1) (ln l1 1) (fun h => pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x (rt nl ((cfG ratR 1).mu g h) y)) =
      I ratR (wn w1 1) (ln l1 1) (fun h => pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x (rt nl h y)) := by
  refine (conf w1 l1 E hq 1 (fun h => pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x (rt nl h y)) (pn_le _ E e2 1 _ ?_)).2 g
  exact pn_cg _ 1 (fun h => I ratR (wn w1 m) (ln l1 m) (fun j => Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl h y) (rt m h j))) _ (fun h => (avh nl m a b s t L P0 k0 d Kt w1 l1 E hq e2 h n x (rt nl h y)).symm)
    (pn_sm _ _ (ln l1 m) 1 (fun h j => Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl h y) (rt m h j)) (fun j => RotBox.qn_k nl m a b s t L P0 k0 d Kt w1 l1 (j, y) n x))

variable (hs : ∀ l, l < nl → s l < m + 1) (ht : ∀ l, l < nl → t l < m + 1)

theorem cj2 (p g x r : H4 Q) : qm ratR (qm ratR (qm ratR p g) x) (qc ratR (qm ratR r g)) = qm ratR (qm ratR p (qm ratR (qm ratR g x) (qc ratR g))) (qc ratR r) := by
  rw [qc_qm]
  repeat rw [qm_assoc]

include hq e2 hs ht in
/-- **all the vertices summed** -/
theorem fw (x y : Cf ratR nl) : Av ratR (wn w1 1) (ln l1 1) (rt nl) (Wm nl m a b s t L P0 Kt w1 l1) x y = SliceLoss.Wt nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 x y := by
  have pg : PN E (m + 1) (fun h => Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x (ga (m + 1) nl s t h y)) :=
    pn_le _ E e2 (m + 1) _ (jn_qm (D0 a b L P0 Kt) 2 nl _ (jn_po 4 nl _ (jn_ax nl (ratR.add a a) (ratR.add b b) L P0 x) (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt)) (m + 1) _ (qm_ga (m + 1) nl s t y))
  refine Eq.trans ?_ (RootAvg.root w1 l1 E hq m _ pg).symm
  refine ((I_pr ratR w1 l1 (wn w1 0) (ln l1 0) (fun g : Cf ratR 1 => Wm nl m a b s t L P0 Kt w1 l1 x (rt nl g y))).trans (I_cg ratR w1 l1 _ _ (fun g => RootAvg.I_0 w1 l1 (fun z => Wm nl m a b s t L P0 Kt w1 l1 x (rt nl (g, z) y))))).trans ?_
  refine I_cg ratR w1 l1 _ _ (fun g => I_cg ratR (wn w1 m) (ln l1 m) _ _ (fun k => congrArg (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x) (RootAvg.cf_ext _ _ _ (fun i hi => ?_))))
  have r1 : vl ratR nl (rt nl (g, ()) y) i = qm ratR (qm ratR g.1 (vl ratR nl y i)) (qc ratR g.1) := GaugeAct.vl_ga 1 nl (fun _ => 0) (fun _ => 0) (g, ()) y i hi
  rw [GaugeAct.vl_ga m nl s t k _ i hi, GaugeAct.vl_ga (m + 1) nl s t _ y i hi, r1, RootAvg.fil_mu g m k _ (hs i hi), RootAvg.fil_mu g m k _ (ht i hi), filv m k _ (hs i hi), filv m k _ (ht i hi)]
  exact (cj2 _ _ _ _).symm

variable (w11 : sm ratR w1 l1 = ratR.one)

include hL hP hq e1 e2 hs ht w11 in
/-- **the trace of the averaged kernel** -/
theorem tr (n : Nat) :
    I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) n p p) =
      ratR.mul (pe ratR e (n + 1)) (I ratR (uu nl m k0 d w1) (ln l1 nl) (fun x => pow ratR (uu nl m k0 d w1) (SliceLoss.Wt nl (m + 1) s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1) (ln l1 nl) n x x)) := by
  have u1 := LargeCut.av_c ratR (wn w1 1) (ln l1 1) (wn_one w1 l1 w11 1)
  have s1 : ∀ p : Cp nl m, pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) n p p =
      I ratR (wn w1 1) (ln l1 1) (fun k => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k p)) := fun p =>
    RootEnd.ends ratR _ _ (wn w1 1) (ln l1 1) (Vp nl m a b s t L P0 k0 d e Kt) (Ro nl m) (cfG ratR 1).mu (RotBox.hV nl m a b s t L P0 k0 d e Kt hL hP) (RotBox.hG nl m) (RotBox.hI nl m a b s t L P0 k0 d e Kt w1 l1 E hq e1 e2)
      (RotBox.hJ nl m a b s t L P0 k0 d e Kt w1 l1 E hq e2) u1 n p p
  refine (I_cg ratR _ _ _ _ s1).trans ?_
  refine (OrbitCell.sw2 ratR _ _ (wn w1 1) (ln l1 1) (fun k p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n p (Ro nl m k p))).symm.trans ?_
  refine (I_cg ratR _ _ _ _ (fun k => trk nl m a b s t L P0 k0 d e Kt w1 l1 E hq e2 k n)).trans ?_
  rw [I_c]
  refine congrArg (ratR.mul (pe ratR e (n + 1))) ?_
  refine (OrbitCell.sw2 ratR (uu nl m k0 d w1) (ln l1 nl) (wn w1 1) (ln l1 1) (fun k x => pow ratR (uu nl m k0 d w1) (Wm nl m a b s t L P0 Kt w1 l1) (ln l1 nl) n x (rt nl k x))).trans ?_
  refine I_cg ratR _ _ _ _ (fun x => ?_)
  refine Eq.trans ?_ (pow_c (uu nl m k0 d w1) (ln l1 nl) _ _ (fw nl m a b s t L P0 Kt w1 l1 E hq e2 hs ht) n x x)
  exact (RootEnd.ends ratR (uu nl m k0 d w1) (ln l1 nl) (wn w1 1) (ln l1 1) (Wm nl m a b s t L P0 Kt w1 l1) (rt nl) (cfG ratR 1).mu (hV nl m a b s t L P0 Kt w1 l1 hL hP E hq e2) (hG nl)
    (hI nl m a b s t L P0 k0 d Kt w1 l1 E hq e1) (hJ nl m a b s t L P0 k0 d Kt w1 l1 E hq e2) u1 n x x).symm
end

end PairTr
#print axioms PairTr.pow_c
#print axioms PairTr.filv
#print axioms PairTr.qn_hh
#print axioms PairTr.avh
#print axioms PairTr.trk
#print axioms PairTr.hG
#print axioms PairTr.hV
#print axioms PairTr.pw_x
#print axioms PairTr.hI
#print axioms PairTr.hJ
#print axioms PairTr.cj2
#print axioms PairTr.fw
#print axioms PairTr.tr
