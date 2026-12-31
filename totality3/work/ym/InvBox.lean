/-
  ym/InvBox — T45, CL1-b3 (Band0, region of BandP, step 47m-12s): the sums over the points of the box are invariant under the shifts of the exchange.
  This is the condition Iv2 of ym/ExchTwo for the kernel of ym/KerPt.  The product of the kernel with its powers is a polynomial in the time links and in the
  links of the slice, of a degree which does not depend on the number of the steps, and a finite sum on SU(2) which is exact up to this degree is invariant.
    sf       the shift of a point by a family of quaternions, defined for all families, and its value at unit quaternions (sf_p)
    qn_x     the powers with the last time links kept have the same degree in the first slice for all n
    fx fh    the product as a polynomial of the slice and of the time links
    iv2      **the invariance, for a sum over one link which is exact up to the degree E**
  Lean 4 core only, no axioms.
-/
import ym.LoBox
import ym.KerFix

namespace InvBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap JointPoly PolyLoss
open SliceGp (Un Cf vl unG cfG)
open GaugeAct (ul ga qm_ga ax_cm jn_ax)
open EnBase (Cp pt mk)
open TreeKer (prl prw Qn)
open TreeTail (ps)
open TreeWt (tw)
open TrunStep (Ve cof Mx)
open KerFix (dg w_1 ax_2)
open KerPt (fi Vp)
open PtVec (Pt shf)
open StpBox (Pe)

/-- a quaternion as a point of the group, 1 if it is not a unit -/
def lnk (q : H4 Q) : Un ratR :=
  match LibSqrtLip.decQ (qn ratR q) ratR.one with
  | isTrue h => ⟨q, h⟩
  | isFalse _ => (unG ratR).on
theorem lnk_e (q : H4 Q) (h : qn ratR q = ratR.one) : lnk q = ⟨q, h⟩ := by
  unfold lnk
  cases LibSqrtLip.decQ (qn ratR q) ratR.one with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n
def mk' : (n : Nat) → (Nat → H4 Q) → Cf ratR n
  | 0, _ => ()
  | n + 1, f => (lnk (f 0), mk' n (fun i => f (i + 1)))
theorem mk_e : ∀ n f (h : ∀ i, qn ratR (f i) = ratR.one), mk' n f = mk n f h
  | 0, _, _ => rfl
  | n + 1, f, h => Prod.ext (lnk_e _ (h 0)) (mk_e n (fun i => f (i + 1)) (fun i => h (i + 1)))

variable (nl m : Nat)

/-- **the shift of a point** -/
def sf (x : Cp nl m) (r : Pt Q) : Cp nl m := ((cfG ratR m).mu x.1 (mk' m r.h), (cfG ratR nl).mu x.2 (mk' nl r.g))
theorem sf_p (B : Cf ratR nl) (x : Cp nl m) (r : Pt Q) (u : StpBox.Un ratR r) (o : PtVec.Ot ratR nl m r) : Pe (pt nl m B (sf nl m x r)) (shf ratR (pt nl m B x) r) := by
  unfold sf
  rw [mk_e m r.h u.h, mk_e nl r.g u.g]
  exact EnBase.sh nl m B x r u o

variable (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (k0 : Nat) (d e : Q) (Kt : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))

/-- the degree of the kernel -/
def D0 : Nat := dg (ratR.add a a) (ratR.add b b) L P0 Kt
/-- the powers with the last time links kept -/
def Qb : Nat → Cf ratR nl → Cf ratR nl → Cf ratR m → Q :=
  Qn ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fi nl m k0) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d

/-- **the degree in the first slice** -/
theorem qn_x (y : Cf ratR nl) (h : Cf ratR m) : ∀ n, PN (D0 a b L P0 Kt) nl (fun x => Qb nl m a b s t L P0 k0 d Kt w1 l1 n x y h)
  | 0 => jn_pn _ nl _ (jn_po 4 nl _ (jn_cg 4 nl _ _ (fun x => ax_cm nl (ratR.add a a) (ratR.add b b) L P0 x (ga m nl s t h y)) (jn_ax nl (ratR.add a a) (ratR.add b b) L P0 (ga m nl s t h y))) (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt))
  | n + 1 => pn_sm (D0 a b L P0 Kt) _ (ln l1 nl) nl (fun x z => ratR.mul (SliceLoss.Wt nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 x z) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n z y h))
      (fun z => pn_cs _ nl _ _ (w_1 nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 z))

/-- the weight of the tree links -/
theorem fi_p : PN (m * (k0 * 4)) nl (fi nl m k0) :=
  TreeBox.pr_pn (k0 * 4) nl m (fun z i => ps (k0 * 4) (ul nl z i)) (fun i => TreeBox.pnl (k0 * 4) (ps (k0 * 4)) (TreeTail.pk_pd (k0 * 4)) nl i)

/-- the product of the kernel with its powers -/
def Fp (n : Nat) (u v z : Cp nl m) : Q :=
  ratR.mul (Vp nl m a b s t L P0 k0 d e Kt u z) (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n z v)

/-- the constant factor -/
def Cc (n : Nat) (u v : Cp nl m) : Q := ratR.mul (ratR.mul (ratR.mul e d) (fi nl m k0 u.2)) (ratR.mul (ratR.mul (TreeKer.pe ratR e (n + 1)) d) (fi nl m k0 v.2))

theorem fp_e (n : Nat) (u v z : Cp nl m) : Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v z =
    ratR.mul (Cc nl m k0 d e n u v) (ratR.mul (ratR.mul (fi nl m k0 z.2) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt u.2 (ga m nl s t z.1 z.2))) (ratR.mul (fi nl m k0 z.2) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n z.2 v.2 v.1))) := by
  have g := TreeKer.pw_v ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fi nl m k0) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d e n z v
  unfold Fp
  refine (congrArg (ratR.mul (Vp nl m a b s t L P0 k0 d e Kt u z)) g).trans ?_
  show ratR.mul (ratR.mul (ratR.mul e d) (ratR.mul (ratR.mul (fi nl m k0 u.2) (fi nl m k0 z.2)) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt u.2 (ga m nl s t z.1 z.2))))
    (ratR.mul (ratR.mul (TreeKer.pe ratR e (n + 1)) d) (ratR.mul (ratR.mul (fi nl m k0 z.2) (fi nl m k0 v.2)) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n z.2 v.2 v.1))) = _
  unfold Cc
  generalize Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt u.2 (ga m nl s t z.1 z.2) = x1
  generalize Qb nl m a b s t L P0 k0 d Kt w1 l1 n z.2 v.2 v.1 = x2
  generalize TreeKer.pe ratR e (n + 1) = x3
  generalize fi nl m k0 u.2 = x4
  generalize fi nl m k0 v.2 = x5
  generalize fi nl m k0 z.2 = x6
  lib_ring

/-- the degree in the slice -/
def Dx : Nat := (m * (k0 * 4) + D0 a b L P0 Kt) + (m * (k0 * 4) + D0 a b L P0 Kt)

/-- **a polynomial of the slice** -/
theorem fx (n : Nat) (u v : Cp nl m) (h : Cf ratR m) : PN (Dx m a b L P0 k0 Kt) nl (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x)) := by
  refine pn_cg _ nl _ _ (fun x => fp_e nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x)) ?_
  refine pn_sc _ nl _ _ (pn_mu _ _ nl _ _ (pn_mu _ _ nl _ _ (fi_p nl m k0) ?_) (pn_mu _ _ nl _ _ (fi_p nl m k0) (qn_x nl m a b s t L P0 k0 d Kt w1 l1 v.2 v.1 n)))
  exact jn_pn _ nl _ (jn_po 4 nl _ (ax_2 nl m s t (ratR.add a a) (ratR.add b b) L P0 h u.2) (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt))

/-- **a polynomial of the time links** -/
theorem fh (n : Nat) (u v : Cp nl m) (x : Cf ratR nl) : PN (nl * (D0 a b L P0 Kt * 2)) m (fun h => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x)) := by
  refine pn_cg _ m _ _ (fun h => fp_e nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x)) ?_
  refine pn_sc _ m _ _ (pn_cs _ m (ratR.mul (fi nl m k0 x) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n x v.2 v.1)) (fun h => ratR.mul (fi nl m k0 x) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt u.2 (ga m nl s t h x)))
    (pn_sc _ m (fi nl m k0 x) (fun h => Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt u.2 (ga m nl s t h x)) ?_))
  exact jn_qm (D0 a b L P0 Kt) 2 nl _ (jn_po 4 nl _ (jn_ax nl (ratR.add a a) (ratR.add b b) L P0 u.2) (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt)) m _ (qm_ga m nl s t x)

/-- **the sums are invariant under the shifts** -/
theorem iv2 (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L P0 k0 Kt ≤ E) (e2 : nl * (D0 a b L P0 Kt * 2) ≤ E) :
    ExchTwo.Iv2 nl m (sf nl m) (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) := fun r _ _ n u v => by
  show I ratR _ _ (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (sf nl m z r)) = I ratR _ _ (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v z)
  have q := fun f : Cp nl m → Q => TreeKer.prI ratR (wn w1 nl) (ln l1 nl) (wn w1 m) f (ln l1 m)
  refine (q (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (sf nl m z r))).trans (Eq.trans ?_ (q (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v z)).symm)
  have i1 : ∀ h : Cf ratR m, I ratR (wn w1 nl) (ln l1 nl) (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (sf nl m (h, x) r)) =
      I ratR (wn w1 nl) (ln l1 nl) (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v ((cfG ratR m).mu h (mk' m r.h), x)) := fun h =>
    (conf w1 l1 E hq nl _ (pn_le _ E e1 nl _ (fx nl m a b s t L P0 k0 d e Kt w1 l1 n u v ((cfG ratR m).mu h (mk' m r.h))))).1 (mk' nl r.g)
  refine (I_cg ratR (wn w1 m) (ln l1 m) _ _ i1).trans ?_
  have p : PN E m (fun h => I ratR (wn w1 nl) (ln l1 nl) (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x))) :=
    pn_sm E (wn w1 nl) (ln l1 nl) m (fun h x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x)) (fun x => pn_le _ E e2 m _ (fh nl m a b s t L P0 k0 d e Kt w1 l1 n u v x))
  exact (conf w1 l1 E hq m _ p).1 (mk' m r.h)

end InvBox
#print axioms InvBox.lnk_e
#print axioms InvBox.mk_e
#print axioms InvBox.sf_p
#print axioms InvBox.qn_x
#print axioms InvBox.fi_p
#print axioms InvBox.fp_e
#print axioms InvBox.fx
#print axioms InvBox.fh
#print axioms InvBox.iv2
