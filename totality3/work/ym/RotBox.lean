/-
  ym/RotBox — T45, CL1-b3 (Band0, region of BandP, step 47m-12z): the constant rotations of the box satisfy what ym/RotMul asks for.
  A point is a pair (h, x) of time links and a slice; the rotation by the constant k is (k h k*, k x k*), link by link (R).
    fl      the invariance of the sums for the powers in front of V follows from that for the powers behind V
    ga_rt   a gauge transformation and a constant rotation: (k h k*) acting on k x k* is k (h acting on x) k*
    hV      **the kernel with the root fixed does not change if both points are rotated**
    hI hJ   **the sums over the points and over the rotations are invariant**, for finite sums on SU(2) which are exact up to the degree E
    box     so the loss bound of the kernel averaged over the constant rotations follows from the exchange inequality in the box, if the cut closed paths carry
            at most one half of the trace; both are hypotheses here
  Lean 4 core only, no axioms.
-/
import ym.RotMul
import ym.InvBox
import ym.LargeCut

namespace RotBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open RectStokes (qm_assoc inv_r one_qm qm_one qc_qm)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv LinkInv PolyMap JointPoly PolyLoss
open SliceGp (Un Cf vl unG cfG un_ext)
open GaugeAct (ul ga qm_ga jn_ax can' cjw)
open EnBase (Cp)
open TreeKer (prl prw)
open TreeTail (ps)
open TrunStep (Ve cof Mx)
open KerPt (fi Vp)
open InvBox (D0 Qb Fp fx fh Dx)
open RootEnd (Av)
open SU2Char (cN)

/-! ## the invariance on the other side -/

section
open YMChain
variable {R : Type} (K : DetChain.CRing R) {A H : Type} (w : A → R) (l : List A) (V : A → A → R) (G : H → A → A)
  (hI : ∀ n g x y, I K w l (fun z => K.mul (V x (G g z)) (pow K w V l n (G g z) y)) = I K w l (fun z => K.mul (V x z) (pow K w V l n z y)))

theorem ex (f : A → A) (n : Nat) (x y : A) : I K w l (fun z => K.mul (pow K w V l (n + 1) x (f z)) (V (f z) y)) = I K w l (fun a => K.mul (V x a) (I K w l (fun z => K.mul (pow K w V l n a (f z)) (V (f z) y)))) := by
  have e1 : I K w l (fun z => K.mul (pow K w V l (n + 1) x (f z)) (V (f z) y)) = I K w l (fun z => I K w l (fun a => K.mul (V x a) (K.mul (pow K w V l n a (f z)) (V (f z) y)))) := I_cg K w l _ _ (fun z => by
    show K.mul (I K w l (fun a => K.mul (V x a) (pow K w V l n a (f z)))) (V (f z) y) = _
    rw [K.mul_comm, ← I_c]
    refine I_cg K w l _ _ (fun a => ?_)
    generalize V x a = p
    generalize pow K w V l n a (f z) = q
    generalize V (f z) y = r
    lib_ring)
  rw [e1, I_sw K w l (fun z a => K.mul (V x a) (K.mul (pow K w V l n a (f z)) (V (f z) y)))]
  exact I_cg K w l _ _ (fun a => I_c K w l (V x a) (fun z => K.mul (pow K w V l n a (f z)) (V (f z) y)))

include hI in
/-- **the powers in front** -/
theorem fl : ∀ n g x y, I K w l (fun z => K.mul (pow K w V l n x (G g z)) (V (G g z) y)) = I K w l (fun z => K.mul (pow K w V l n x z) (V z y))
  | 0, g, x, y => hI 0 g x y
  | n + 1, g, x, y => by
    rw [ex K w l V (G g) n x y, ex K w l V (fun z => z) n x y]
    exact I_cg K w l _ _ (fun a => by rw [fl n g a y])
end

/-! ## the rotations -/

/-- the constant rotation -/
def rt (n : Nat) (k : Cf ratR 1) (x : Cf ratR n) : Cf ratR n := ga 1 n (fun _ => 0) (fun _ => 0) k x

theorem ul_rt (k : Cf ratR 1) : ∀ n (x : Cf ratR n) i, ul n (rt n k x) i = (unG ratR).mu ((unG ratR).mu k.1 (ul n x i)) ((unG ratR).iv k.1)
  | 0, _, _ => un_ext ratR _ _ (by
    show qo ratR = qm ratR (qm ratR k.1.1 (qo ratR)) (qc ratR k.1.1)
    rw [qm_one, inv_r ratR k.1.1 k.1.2])
  | _ + 1, _, 0 => rfl
  | n + 1, x, i + 1 => ul_rt k n x.2 i

theorem cj_e (k a x b : H4 Q) (hk : qn ratR k = ratR.one) :
    qm ratR (qm ratR (qm ratR (qm ratR k a) (qc ratR k)) (qm ratR (qm ratR k x) (qc ratR k))) (qc ratR (qm ratR (qm ratR k b) (qc ratR k))) =
      qm ratR (qm ratR k (qm ratR (qm ratR a x) (qc ratR b))) (qc ratR k) := by
  rw [qc_qm, qc_qm, TorusComb.qcc]
  repeat rw [qm_assoc]
  rw [can' k _ hk, can' k _ hk]

/-- **a transformation and a constant rotation** -/
theorem ga_rt (m : Nat) (k : Cf ratR 1) (h : Cf ratR m) : ∀ n s t (x : Cf ratR n), ga m n s t (rt m k h) (rt n k x) = rt n k (ga m n s t h x)
  | 0, _, _, _ => rfl
  | n + 1, s, t, x => by
    refine Prod.ext (un_ext ratR _ _ ?_) (ga_rt m k h n (fun i => s (i + 1)) (fun i => t (i + 1)) x.2)
    show qm ratR (qm ratR (ul m (rt m k h) (s 0)).1 (qm ratR (qm ratR k.1.1 x.1.1) (qc ratR k.1.1))) (qc ratR (ul m (rt m k h) (t 0)).1) =
      qm ratR (qm ratR k.1.1 (qm ratR (qm ratR (ul m h (s 0)).1 x.1.1) (qc ratR (ul m h (t 0)).1))) (qc ratR k.1.1)
    rw [ul_rt, ul_rt]
    exact cj_e _ _ _ _ k.1.2

theorem ps_rt (j : Nat) (k u : Un ratR) : ps j ((unG ratR).mu ((unG ratR).mu k u) ((unG ratR).iv k)) = ps j u := by
  have e : (qm ratR (qm ratR k.1 u.1) (qc ratR k.1)).w = u.1.w := by
    rw [qm_assoc]
    exact cjw k.1 u.1 k.2
  exact congrArg (fun q => PolyCut.pw ratR (ratR.mul WedgeLoss.hf (ratR.add ratR.one q)) j) e

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (k0 : Nat) (d e : Q) (Kt : Nat)
variable (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → GaugeAct.Cl nl s t p)

theorem fi_rt (k : Cf ratR 1) (x : Cf ratR nl) : fi nl m k0 (rt nl k x) = fi nl m k0 x :=
  prc m _ _ (fun i => (congrArg (ps (k0 * 4)) (ul_rt k nl x i)).trans (ps_rt (k0 * 4) k.1 (ul nl x i)))
where
  prc : ∀ (m : Nat) (f g : Nat → Q), (∀ i, f i = g i) → TreeWt.Pr m f = TreeWt.Pr m g
    | 0, _, _, _ => rfl
    | m + 1, f, g, h => by
      show ratR.mul (f 0) (TreeWt.Pr m (fun i => f (i + 1))) = ratR.mul (g 0) (TreeWt.Pr m (fun i => g (i + 1)))
      rw [h 0, prc m _ _ (fun i => h (i + 1))]

include hL hP in
theorem ve_rt (k : Cf ratR 1) (x y : Cf ratR nl) : Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt (rt nl k x) (rt nl k y) = Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x y :=
  congrArg (po (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt)) (GaugeAct.ax_ga 1 nl (fun _ => 0) (fun _ => 0) (ratR.add a a) (ratR.add b b) L P0 hL
    (fun p hp => ⟨(hP p hp).l1, (hP p hp).l2, (hP p hp).l3, (hP p hp).l4, rfl, rfl, rfl, rfl⟩) k x y)

/-- the rotation of a point -/
def Ro (k : Cf ratR 1) (p : Cp nl m) : Cp nl m := (rt m k p.1, rt nl k p.2)

theorem hG (g h : Cf ratR 1) (y : Cp nl m) : Ro nl m g (Ro nl m h y) = Ro nl m ((cfG ratR 1).mu g h) y :=
  Prod.ext (GaugeAct.ga_mu 1 m _ _ g h y.1) (GaugeAct.ga_mu 1 nl _ _ g h y.2)

include hL hP in
/-- **the kernel does not change** -/
theorem hV (k : Cf ratR 1) (x y : Cp nl m) : Vp nl m a b s t L P0 k0 d e Kt (Ro nl m k x) (Ro nl m k y) = Vp nl m a b s t L P0 k0 d e Kt x y := by
  show ratR.mul (ratR.mul e d) (ratR.mul (ratR.mul (fi nl m k0 (rt nl k x.2)) (fi nl m k0 (rt nl k y.2))) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt (rt nl k x.2) (ga m nl s t (rt m k y.1) (rt nl k y.2)))) = _
  rw [fi_rt, fi_rt, ga_rt, ve_rt nl a b s t L P0 Kt hL hP]
  rfl

variable (w1 : Un ratR → Q) (l1 : List (Un ratR))

/-- the powers as polynomials of the rotation of the last point -/
theorem qn_k (y : Cp nl m) : ∀ n x, PN (nl * (D0 a b L P0 Kt * 2)) 1 (fun k => Qb nl m a b s t L P0 k0 d Kt w1 l1 n x (rt nl k y.2) (rt m k y.1))
  | 0, x => by
    refine pn_cg _ 1 (fun k => Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x (rt nl k (ga m nl s t y.1 y.2))) _ (fun k => congrArg (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x) (ga_rt m k y.1 nl s t y.2)) ?_
    exact jn_qm (D0 a b L P0 Kt) 2 nl _ (jn_po 4 nl _ (jn_ax nl (ratR.add a a) (ratR.add b b) L P0 x) (cof (Mx (ratR.add a a) (ratR.add b b) L P0) Kt)) 1 _ (qm_ga 1 nl (fun _ => 0) (fun _ => 0) (ga m nl s t y.1 y.2))
  | n + 1, x => pn_sm _ _ (ln l1 nl) 1 (fun k z => ratR.mul (SliceLoss.Wt nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 x z) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n z (rt nl k y.2) (rt m k y.1)))
      (fun z => pn_sc _ 1 (SliceLoss.Wt nl m s t (ratR.add a a) (ratR.add b b) L P0 Kt w1 l1 x z) (fun k => Qb nl m a b s t L P0 k0 d Kt w1 l1 n z (rt nl k y.2) (rt m k y.1)) (qn_k y n z))

variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (e1 : Dx m a b L P0 k0 Kt ≤ E) (e2 : nl * (D0 a b L P0 Kt * 2) ≤ E)

include hq e1 e2 in
/-- **the sums over the points** -/
theorem hI (n : Nat) (k : Cf ratR 1) (u v : Cp nl m) :
    I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun z => ratR.mul (Vp nl m a b s t L P0 k0 d e Kt u (Ro nl m k z)) (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n (Ro nl m k z) v)) =
      I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun z => ratR.mul (Vp nl m a b s t L P0 k0 d e Kt u z) (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n z v)) := by
  show I ratR _ _ (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (Ro nl m k z)) = I ratR _ _ (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v z)
  have q := fun f : Cp nl m → Q => TreeKer.prI ratR (wn w1 nl) (ln l1 nl) (wn w1 m) f (ln l1 m)
  refine (q (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (Ro nl m k z))).trans (Eq.trans ?_ (q (fun z => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v z)).symm)
  have i1 : ∀ h : Cf ratR m, I ratR (wn w1 nl) (ln l1 nl) (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (Ro nl m k (h, x))) =
      I ratR (wn w1 nl) (ln l1 nl) (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (rt m k h, x)) := fun h =>
    GaugeAct.inv_ga 1 nl E (wn w1 nl) (ln l1 nl) (conf w1 l1 E hq nl) (fun _ => 0) (fun _ => 0) k (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (rt m k h, x)) (pn_le _ E e1 nl _ (fx nl m a b s t L P0 k0 d e Kt w1 l1 n u v (rt m k h)))
  refine (I_cg ratR (wn w1 m) (ln l1 m) _ _ i1).trans ?_
  have p : PN E m (fun h => I ratR (wn w1 nl) (ln l1 nl) (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x))) :=
    pn_sm E (wn w1 nl) (ln l1 nl) m (fun h x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x)) (fun x => pn_le _ E e2 m _ (fh nl m a b s t L P0 k0 d e Kt w1 l1 n u v x))
  exact GaugeAct.inv_ga 1 m E (wn w1 m) (ln l1 m) (conf w1 l1 E hq m) (fun _ => 0) (fun _ => 0) k (fun h => I ratR (wn w1 nl) (ln l1 nl) (fun x => Fp nl m a b s t L P0 k0 d e Kt w1 l1 n u v (h, x))) p

include hq e2 in
/-- **the sums over the rotations** -/
theorem hJ (n : Nat) (g : Cf ratR 1) (x y : Cp nl m) :
    I ratR (wn w1 1) (ln l1 1) (fun h => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n x (Ro nl m ((cfG ratR 1).mu g h) y)) =
      I ratR (wn w1 1) (ln l1 1) (fun h => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n x (Ro nl m h y)) := by
  refine (conf w1 l1 E hq 1 (fun h => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) n x (Ro nl m h y)) (pn_le _ E e2 1 _ ?_)).2 g
  refine pn_cg _ 1 (fun h => ratR.mul (ratR.mul (ratR.mul (TreeKer.pe ratR e (n + 1)) d) (ratR.mul (fi nl m k0 x.2) (fi nl m k0 y.2))) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n x.2 (rt nl h y.2) (rt m h y.1))) _ (fun h => ?_)
    (pn_sc _ 1 (ratR.mul (ratR.mul (TreeKer.pe ratR e (n + 1)) d) (ratR.mul (fi nl m k0 x.2) (fi nl m k0 y.2))) _ (qn_k nl m a b s t L P0 k0 d Kt w1 l1 y n x.2))
  refine (TreeKer.pw_v ratR (wn w1 nl) (ln l1 nl) (wn w1 m) (ln l1 m) (fi nl m k0) (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt) (ga m nl s t) d e n x (Ro nl m h y)).trans ?_
  show ratR.mul (ratR.mul (TreeKer.pe ratR e (n + 1)) d) (ratR.mul (ratR.mul (fi nl m k0 x.2) (fi nl m k0 (rt nl h y.2))) (Qb nl m a b s t L P0 k0 d Kt w1 l1 n x.2 (rt nl h y.2) (rt m h y.1))) = _
  rw [fi_rt]
  exact (ratR.mul_assoc _ _ _).symm

/-- the kernel averaged over the constant rotations -/
def Wa : Cp nl m → Cp nl m → Q := Av ratR (wn w1 1) (ln l1 1) (Ro nl m) (Vp nl m a b s t L P0 k0 d e Kt)

include hL hP hq e1 e2 in
/-- **the loss of the averaged kernel of the box** -/
theorem box (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one) (U : Cp nl m → Cp nl m → Q) (U0 : ∀ x y, ratO.le ratR.zero (U x y)) (UV : ∀ x y, ratO.le (U x y) (Vp nl m a b s t L P0 k0 d e Kt x y))
    (wp : ∀ z, ratO.le ratR.zero (prw ratR (wn w1 nl) (wn w1 m) z)) (i n : Nat) (C : List (List (Cp nl m))) (hC : ∀ f : Cp nl m → Q, sm ratR f (BoxModes.li (fun c => c) C) = sm ratR f (prl (ln l1 nl) (ln l1 m))) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ)
    (Hw : OneWay.Ow ratR ratO C (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) U (prl (ln l1 nl) (ln l1 m)) i) (pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Vp nl m a b s t L P0 k0 d e Kt) (prl (ln l1 nl) (ln l1 m)) i) ρ)
    (hb : ratO.le (ratR.add (ratR.mul (cN ratR (i + 1)) (OneAv.Tq ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (i + n)))
        (ratR.mul (cN ratR (i + 1)) (OneAv.Tq ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (Vp nl m a b s t L P0 k0 d e Kt) U (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (i + n))))
      (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) (i + n + 1) p p))) :
    ratO.le (ratR.mul (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) (i + n + 1) p p))
        (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) (i + n + 1) p p)))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) ρ) (cN ratR C.length))
        (I ratR (prw ratR (wn w1 nl) (wn w1 m)) (prl (ln l1 nl) (ln l1 m)) (fun p => pow ratR (prw ratR (wn w1 nl) (wn w1 m)) (Wa nl m a b s t L P0 k0 d e Kt w1 l1) (prl (ln l1 nl) (ln l1 m)) (i + n + 1 + (i + n + 1) + 1) p p))) :=
  have hi := hI nl m a b s t L P0 k0 d e Kt w1 l1 E hq e1 e2
  RotMul.loss ratR ratO _ _ (wn w1 1) (ln l1 1) (Vp nl m a b s t L P0 k0 d e Kt) (Ro nl m) (cfG ratR 1).mu (hV nl m a b s t L P0 k0 d e Kt hL hP) (hG nl m) hi
    (hJ nl m a b s t L P0 k0 d e Kt w1 l1 E hq e2) (fl ratR _ _ _ (Ro nl m) hi) (LargeCut.av_c ratR _ _ (wn_one w1 l1 w11 1)) U (GaussPos.one_nn ratR ratO) U0 UV wp (wn_nn w1 w0 1)
    (fun x y => ratO.le_trans _ _ _ (U0 x y) (UV x y)) i n C hC ρ ρ0 Hw hb
end

end RotBox
#print axioms RotBox.ex
#print axioms RotBox.fl
#print axioms RotBox.ul_rt
#print axioms RotBox.cj_e
#print axioms RotBox.ga_rt
#print axioms RotBox.ps_rt
#print axioms RotBox.fi_rt
#print axioms RotBox.ve_rt
#print axioms RotBox.hG
#print axioms RotBox.hV
#print axioms RotBox.qn_k
#print axioms RotBox.hI
#print axioms RotBox.hJ
#print axioms RotBox.box
