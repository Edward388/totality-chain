/-
  ym/GtUni — T45, CL1-b3 (Band0, region of BandP, step 47m-12i): one explicit bound of the terms of the exchange for all bases.
  In ym/ExchUni.gt_bd the bound of the terms of a path came from the matrix of the forms and was chosen after the base.  The cells of ym/OneWay have different bases.
    r0cs     κ |mixed part at the second point| ≤ κ² q(x, y) + D(u, u)
    q2       q(x, y) ≤ 2 A(x, x) + 2 D(y, y)
    nbS      a vector with coordinates between −1 and 1 has links of size ≤ 2
    gtU      **all terms of all paths of such vectors, over all bases, are at most 4 Ub(2) + Ub(6)**, Ub(c) = M (4 c)² + n |T| c²
  So F and the order of the truncation in ym/ExchNum.exch3 can be chosen before the points, the cells and their bases.
  Lean 4 core only, no axioms.
-/
import ym.EnBase

namespace GtUni

open YMChain UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open RadMom (ab ab_add ab_nn)
open FixBase (z0)
open StepRev (bs)
open VecSol (Vc co ze)
open ClassPath (Lb)
open GenSwap (Bl)
open GenLast (Pp Rr ft)
open FormSwap (tw)
open BoxPt
open ExchFirst (Ub p0cs up)
open ExchUni (S1)

section
variable {R : Type} {K : DetChain.CRing R} (O : ORing K) {X : Type} {ad : X → X → X} {ng : X → X} {sc : R → X → X} {ze : X}
  {A C D : X → X → R} (bA : Lb K ad ng sc ze A) (bD : Lb K ad ng sc ze D) (bC : Bl K ad ng sc ze C)
variable (q0 : ∀ x y, O.le K.zero (GenSwap.q K A C D x y))

include bA bD bC q0 in
/-- **the mixed part at the second point against the form** -/
theorem r0cs (κ : R) (x y u : X) : ab K O (K.mul κ (Rr K C D x y u)) (K.add (K.mul (K.mul κ κ) (GenSwap.q K A C D x y)) (D u u)) := by
  have p := q0 (sc κ x) (ad (sc κ y) u)
  have m := q0 (sc κ x) (ad (sc κ y) (ng u))
  unfold GenSwap.q at p m
  simp only [bD.bi.ar, bD.bi.al, bC.ar, bC.sl, bC.sr, bA.sr, bD.sr, bD.bi.nr, bD.bi.nl, bC.nr] at p m
  rw [bA.bi.sy (sc κ x) x, bA.sr, bD.bi.sy (sc κ y) y, bD.bi.sy (sc κ y) u, bD.sr, bD.sr, bD.bi.sy u y] at p m
  unfold Rr GenSwap.q
  constructor
  · refine of_cert K O _ _ _ m ?_
    generalize A x x = a1
    generalize D y y = d1
    generalize D y u = d2
    generalize D u u = d3
    generalize C x y = c1
    generalize C x u = c2
    unfold tw
    lib_ring
  · refine of_cert K O _ _ _ p ?_
    generalize A x x = a1
    generalize D y y = d1
    generalize D y u = d2
    generalize D u u = d3
    generalize C x y = c1
    generalize C x u = c2
    unfold tw
    lib_ring

include bD bC q0 in
theorem q2 (x y : X) : O.le (GenSwap.q K A C D x y) (K.add (K.add (A x x) (A x x)) (K.add (D y y) (D y y))) := by
  have m := q0 x (ng y)
  unfold GenSwap.q at m ⊢
  rw [bC.nr, bD.bi.nr, bD.bi.nl] at m
  refine of_cert K O _ _ _ m ?_
  generalize A x x = a1
  generalize D y y = d1
  generalize C x y = c1
  unfold tw
  lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (nl m : Nat)

theorem sq1 (x : R) (h : ab K O x K.one) : O.le (K.mul x x) K.one :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h.1) (to_sub K O _ _ h.2)) (by lib_ring)

/-- two -/
def t2 : R := K.add K.one K.one

theorem nbp (o1 : O.le K.zero K.one) (d : Nat) (u : Vc R d) (h : S1 K O d u) (j : Nat) : Nb K O (pv K d u j) (t2 K) := by
  refine ⟨nn_add K O _ _ o1 o1, ?_⟩
  have a := to_sub K O _ _ (sq1 K O _ (h (th j)))
  have b := to_sub K O _ _ (sq1 K O _ (h (th j + 1)))
  have c := to_sub K O _ _ (sq1 K O _ (h (th j + 2)))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ a b) c) o1) ?_
  unfold t2
  dsimp only [qn, nr, dot, pv]
  lib_ring

/-- **the links of a vector with small coordinates** -/
theorem nbS (o1 : O.le K.zero K.one) (u : Vc R (dm nl m)) (h : S1 K O (dm nl m) u) : (∀ i, Nb K O (xc K nl m u i) (t2 K)) ∧ (∀ v, Nb K O (hc K nl m u v) (t2 K)) := by
  refine ⟨fun i => ?_, fun v => nbp K O o1 _ u h _⟩
  unfold xc
  cases bl i nl with
  | true => exact nbp K O o1 _ u h i
  | false => exact PathSize.nb_z K O _ (nn_add K O _ _ o1 o1)

/-- six -/
def s6 : R := K.add (K.add (t2 K) (t2 K)) (t2 K)
/-- the bound -/
def Fu (a b n : R) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat) : R :=
  K.add (K.add (K.add (Ub K a b n L P Tr (t2 K)) (Ub K a b n L P Tr (t2 K))) (K.add (Ub K a b n L P Tr (t2 K)) (Ub K a b n L P Tr (t2 K)))) (Ub K a b n L P Tr (s6 K))

variable (X : Nat → H4 R) (a b n : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
variable (a0 : O.le K.zero a) (b0 : O.le K.zero b) (n0 : O.le K.zero n) (rt : Rt K O) (uX : ∀ l, qn K (X l) = K.one)

include a0 b0 n0 rt uX in
/-- the linear parts at small vectors -/
theorem lin (o1 : O.le K.zero K.one) (x y v : Vc R (dm nl m)) (hx : S1 K O _ x) (hy : S1 K O _ y) (hv : (∀ i, Nb K O (xc K nl m v i) (s6 K)) ∧ (∀ w, Nb K O (hc K nl m v w) (s6 K))) :
    ab K O (Pp K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) x y v) (Fu K a b n L P Tr) ∧
    ab K O (Rr K (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) x y v) (Fu K a b n L P Tr) := by
  have bA := lA K nl m X a b n s t L P Tr
  have bD := lD K nl m X a b n s t L P Tr
  have bC := lC K nl m X a b s t L P
  have q0 := qf0 K O nl m X a b n s t L P Tr a0 b0 n0
  have t0 := nn_add K O _ _ o1 o1
  have ux := up K O nl m X a b n s t L P Tr a0 b0 n0 rt uX x (t2 K) t0 (nbS K O nl m o1 x hx).1 (nbS K O nl m o1 x hx).2
  have uy := up K O nl m X a b n s t L P Tr a0 b0 n0 rt uX y (t2 K) t0 (nbS K O nl m o1 y hy).1 (nbS K O nl m o1 y hy).2
  have uv := up K O nl m X a b n s t L P Tr a0 b0 n0 rt uX v (s6 K) (nn_add K O _ _ (nn_add K O _ _ t0 t0) t0) hv.1 hv.2
  have q := O.le_trans _ _ _ (q2 O bD bC q0 x y) (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ ux.1 ux.1) (O.add_le_add _ _ _ _ uy.2 uy.2))
  have e : ∀ z, K.mul K.one z = z := K.one_mul
  have p := p0cs O bA bD bC q0 K.one x y v
  have r := r0cs O bA bD bC q0 K.one x y v
  rw [e, e, e] at p r
  exact ⟨LinBd.ab_mo K O _ _ _ p (O.add_le_add _ _ _ _ q uv.1), LinBd.ab_mo K O _ _ _ r (O.add_le_add _ _ _ _ q uv.2)⟩
end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open PtVec (Pt ph)
open StpBox (Un gt)

/-- the bound is not negative -/
theorem fu_nn (a b n : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) :
    ratO.le ratR.zero (Fu ratR a b n L P Tr) := by
  have u := ExchNum.ub_nn a b n L P Tr a0 b0 n0
  exact nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (u _) (u _)) (nn_add ratR ratO _ _ (u _) (u _))) (u _)

/-- **one bound for all terms, over all bases** -/
theorem gtU (nl m : Nat) (X : Nat → H4 Q) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n)
    (uX : ∀ l, qn ratR (X l) = ratR.one) {S : Type} (ι : S → Pt Q) (ui : ∀ x, Un ratR (ι x)) (h : Nat → Vc Q (dm nl m)) (hh : ∀ t0, S1 ratR ratO (dm nl m) (h t0)) (t0 : Nat) (x x' : S) :
    ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') (Fu ratR a b n L P Tr) := by
  have rt := PolyLoss.rtQ
  have o1 := GaussPos.one_nn ratR ratO
  have px : ∀ x, S1 ratR ratO (dm nl m) (ph nl m (ι x)) := fun x => LinBd.ph1 ratR ratO rt o1 nl m _ (ui x).h (ui x).g
  have v : ∀ w, S1 ratR ratO (dm nl m) w → (∀ i, Nb ratR ratO (xc ratR nl m (VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m (ι x)) (VecSol.ng ratR _ (ph nl m (ι x')))) w) i) (s6 ratR)) ∧
      (∀ i, Nb ratR ratO (hc ratR nl m (VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m (ι x)) (VecSol.ng ratR _ (ph nl m (ι x')))) w) i) (s6 ratR)) := fun w hw => by
    have u1 := nbS ratR ratO nl m o1 _ (px x)
    have u2 := nbS ratR ratO nl m o1 _ (ExchUni.s1_ng ratR ratO _ _ (px x'))
    have u3 := nbS ratR ratO nl m o1 w hw
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [xc_ad, xc_ad]
      exact nb_add ratR ratO rt _ _ _ _ (nb_add ratR ratO rt _ _ _ _ (u1.1 i) (u2.1 i)) (u3.1 i)
    · have e : ∀ p q : Vc Q (dm nl m), hc ratR nl m (VecSol.ad ratR _ p q) i = qa ratR (hc ratR nl m p i) (hc ratR nl m q i) := fun p q => pv_ad ratR _ p q _
      rw [e, e]
      exact nb_add ratR ratO rt _ _ _ _ (nb_add ratR ratO rt _ _ _ _ (u1.2 i) (u2.2 i)) (u3.2 i)
  cases t0 with
  | zero => exact (lin ratR ratO nl m X a b n s t L P Tr a0 b0 n0 rt uX o1 _ _ _ (hh 0) (hh 1) (v _ (hh 0))).1
  | succ t0 => exact LinBd.ab_ng ratR ratO _ _ (lin ratR ratO nl m X a b n s t L P Tr a0 b0 n0 rt uX o1 _ _ _ (hh t0) (hh (t0 + 1)) (v _ (hh (t0 + 1)))).2
end

end GtUni
#print axioms GtUni.r0cs
#print axioms GtUni.q2
#print axioms GtUni.sq1
#print axioms GtUni.nbp
#print axioms GtUni.nbS
#print axioms GtUni.lin
#print axioms GtUni.fu_nn
#print axioms GtUni.gtU
