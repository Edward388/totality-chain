/-
  ym/GridBox — T45, CL1-b3 (Band0, region of BandP, step 47m-15by): **the action of a box at a point of the grid is a form in the numbers of the point, up to an explicit error**.
  The variables are the numbers off one tree: T.b numbers of the plane parts and S.b numbers of the axis parts (three for each link off the tree).
    F0 FF    the form of the action, and the same with the mass μ
    mass     FF μ x = F0 x + μ |x|²
    piv      **FF μ has pivots, and their product is that of the plane form times that of the axis form**
    mv       the motion of the links given by x, and its size (mv_n)
    sh       the shift given by the configuration y
    act      **|Σ 2 (1 − re P) − F0(x + sh y)| ≤ (number of plaquettes) · e(ρ, s)** at the configuration t(r) c(mv x) y, y being 1 on the tree
  So the shift does not depend on the point x: what is left is a Gaussian grid sum as in ym/PivGrid.  The gauge and the numbers of the sites in the lattice action are not
  treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.AxOne

namespace GridBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open SU2Char (cN)
open TwistGap (H4 V3)
open OrthSys OpHodge SiteForm GaugeLow HalfOb BoxShift SiteOrd TreeAll FreeLnk AxOne
open PivAdd (PD pd)
open PivFun (Is su)
open ModeSum (su_ext su_add su_mul)
open BoxPiv (pick pick_t pick_f)
open RootLow (cj)
open CurlPiv (cj_1 cj_2 Hf)
open TorCurl (pm pc n2 tt)
open BoxAt (u1 nB tB')
open BoxPlq (PL D6 lb Aw Az)
open GaussSum (sm)
open PlaqQuad (dfp)
open RadMom (ab)
open CayLink (sv)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- the function of the numbers C sees the numbers below b -/
theorem gB_x (C C' : Nat → Q) (e : ∀ l, l < S.b → C l = C' l) (d : Nat) (hd : d < 4) (z : Bx i j) : gB S C d z = gB S C' d z := by
  have lt := S.hb.lt d _ hd ((N1 T).1 z)
  show cj T.v (fun _ => ratR.zero) C (S.σ ((1 + T.v) * d + T.κ' z)) = cj T.v (fun _ => ratR.zero) C' (S.σ ((1 + T.v) * d + T.κ' z))
  generalize S.σ ((1 + T.v) * d + T.κ' z) = l at lt ⊢
  cases Nat.lt_or_ge l T.v with
  | inl q => rw [cj_1 _ _ _ q, cj_1 _ _ _ q]
  | inr q =>
    have e' : T.v + (l - T.v) = l := LibNatSub.add_sub_of_le q
    generalize l - T.v = k at e'
    subst e'
    rw [cj_2, cj_2]
    exact e k (Nat.lt_of_add_lt_add_left lt)

/-- the numbers of the axis parts -/
def ca (T : Trs i j) (x : Nat → Q) (l : Nat) : Q := x (T.b + l)

variable (w0 w1 w2 w3 : Q × Q)

/-- **the form of the action** -/
def F0 (x : Nat → Q) : Q := ratR.add (cB (s := sd (S1 i j) (S1 i j)) (bU i w0 j w1 w2 w3) 4 (fB T x)) (cB (s := S1 i j) (tU (nB i j)) 4 (gB S (ca T x)))

/-- the form with the mass μ -/
def FF (μ : Q) (x : Nat → Q) : Q := ratR.add (H1 S μ (ca T x)) ((T.T w0 w1 w2 w3).H μ x)

theorem mass (μ : Q) (x : Nat → Q) : FF S w0 w1 w2 w3 μ x = ratR.add (F0 S w0 w1 w2 w3 x) (ratR.mul μ (su (T.b + S.b) (fun l => ratR.mul (x l) (x l)))) := by
  have m1 : su 4 (fun d => nm (s := S1 i j) (gB S (ca T x) d)) = su S.b (fun l => ratR.mul (ca T x l) (ca T x l)) := CurlPiv.mass 1 T.v S.b T.κ T.κ' (N1 T) S.σ S.t1 S.t2 S.hb (ca T x)
  have m2 : su 4 (fun d => nm (s := sd (S1 i j) (S1 i j)) (fB T x d)) = su T.b (fun l => ratR.mul (x l) (x l)) := CurlPiv.mass 2 (T.v + T.v) T.b (Kr T.v T.κ) (Kr' T.v T.κ') (roots T.hN) T.σ T.t1 T.t2 T.hb x
  rw [BoxPiv.su_spl]
  show ratR.add (ratR.add (cB (s := S1 i j) (tU (nB i j)) 4 (gB S (ca T x))) (ratR.mul μ (su 4 (fun d => nm (s := S1 i j) (gB S (ca T x) d)))))
      (ratR.add (cB (s := sd (S1 i j) (S1 i j)) (bU i w0 j w1 w2 w3) 4 (fB T x)) (ratR.mul μ (su 4 (fun d => nm (s := sd (S1 i j) (S1 i j)) (fB T x d))))) = _
  rw [m1, m2]
  unfold F0
  show _ = ratR.add _ (ratR.mul μ (ratR.add (su S.b (fun l => ratR.mul (ca T x l) (ca T x l))) (su T.b (fun l => ratR.mul (x l) (x l)))))
  generalize cB (s := S1 i j) (tU (nB i j)) 4 (gB S (ca T x)) = x1
  generalize cB (s := sd (S1 i j) (S1 i j)) (bU i w0 j w1 w2 w3) 4 (fB T x) = x2
  generalize su S.b (fun l => ratR.mul (ca T x l) (ca T x l)) = x3
  generalize su T.b (fun l => ratR.mul (x l) (x l)) = x4
  lib_ring

/-- **the pivots of the form** -/
theorem piv (μ : Q) (D1 : PD S.b) (h1 : Is S.b D1 (H1 S μ)) (D2 : PD T.b) (h2 : Is T.b D2 ((T.T w0 w1 w2 w3).H μ)) :
    ∃ E : PD (T.b + S.b), Is (T.b + S.b) E (FF S w0 w1 w2 w3 μ) ∧ pd (T.b + S.b) E = ratR.mul (pd S.b D1) (pd T.b D2) := by
  obtain ⟨E, e1, e2⟩ := PivCat.cat S.b T.b (fun _ _ => ratR.zero) D1 D2 _ _ h1 h2
  refine ⟨E, ⟨e1.1, fun x => (e1.2 x).trans (congrArg (fun t => ratR.add t ((T.T w0 w1 w2 w3).H μ x)) ?_)⟩, e2⟩
  refine PivSum.sees S.b D1 _ h1 _ _ (fun l _ => ?_)
  show ratR.add (x (T.b + l)) (su T.b (fun k => ratR.mul ratR.zero (x k))) = x (T.b + l)
  rw [su_mul]
  generalize su T.b x = t
  generalize x (T.b + l) = t'
  lib_ring

/-! ## the motion -/

variable (v0 v1 v2 v3 : Q × Q)

/-- **the motion of the links** -/
def mv (x : Nat → Q) (a : Nat × Bx i j) : V3 Q :=
  ⟨(hv (tB' i v0 j v1 v2 v3 a.1 a.2) (pf T x a)).1, (hv (tB' i v0 j v1 v2 v3 a.1 a.2) (pf T x a)).2, ratR.mul hf (gB S (ca T x) a.1 a.2)⟩

theorem n2_m (a b : Q × Q) : n2 ratR (pm ratR a b) = ratR.mul (n2 ratR a) (n2 ratR b) := by
  dsimp only [n2, pm]
  lib_ring

theorem n2_c (a : Q × Q) : n2 ratR (pc ratR a) = n2 ratR a := by
  dsimp only [n2, pc]
  lib_ring

theorem cj_n (a : Nat) (x : Nat → Q) (t : Q) (h : ∀ l, ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) (l : Nat) :
    ratO.le (ratR.mul (cj a (fun _ => ratR.zero) x l) (cj a (fun _ => ratR.zero) x l)) (ratR.mul t t) := by
  cases Nat.lt_or_ge l a with
  | inl q =>
    rw [cj_1 _ _ _ q]
    refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO t) ?_
    lib_ring
  | inr q =>
    have e : a + (l - a) = l := LibNatSub.add_sub_of_le q
    generalize l - a = k at e
    subst e
    rw [cj_2]
    exact h k

/-- **the size of the motion** -/
theorem mv_n (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one) (x : Nat → Q) (t : Q)
    (h : ∀ l, ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) (a : Nat × Bx i j) : ratO.le (TwistGap.nr ratR (mv S v0 v1 v2 v3 x a)) (ratR.mul t t) := by
  have u := BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 a.1 a.2
  have p1 : ratO.le (ratR.mul (pf T x a).1 (pf T x a).1) (ratR.mul t t) := cj_n _ x t h _
  have p2 : ratO.le (ratR.mul (pf T x a).2 (pf T x a).2) (ratR.mul t t) := cj_n _ x t h _
  have p3 : ratO.le (ratR.mul (gB S (ca T x) a.1 a.2) (gB S (ca T x) a.1 a.2)) (ratR.mul t t) := cj_n _ (ca T x) t (fun l => h _) _
  unfold mv
  generalize tB' i v0 j v1 v2 v3 a.1 a.2 = r at u ⊢
  generalize pf T x a = q at p1 p2 ⊢
  generalize gB S (ca T x) a.1 a.2 = g at p3 ⊢
  have e : n2 ratR (pm ratR (pc ratR (pm ratR r r)) q) = n2 ratR q := by
    rw [n2_m, n2_c, n2_m, u, ratR.one_mul, ratR.one_mul]
  have e' : TwistGap.nr ratR ⟨(hv r q).1, (hv r q).2, ratR.mul hf g⟩ = ratR.mul (ratR.mul hf hf) (ratR.add (n2 ratR (pm ratR (pc ratR (pm ratR r r)) q)) (ratR.mul g g)) := by
    unfold hv
    generalize pm ratR (pc ratR (pm ratR r r)) q = m
    dsimp only [TwistGap.nr, TwistGap.dot, n2]
    lib_ring
  rw [e', e]
  have q4 : ratR.mul t t = ratR.mul (ratR.mul (ratR.add hf hf) (ratR.add hf hf)) (ratR.mul t t) := by
    rw [hf_e, ratR.one_mul, ratR.one_mul]
  have f0 := TwistGap.sq0 ratR ratO hf
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ (ratR.mul (ratR.mul (ratR.add hf hf) (ratR.add hf hf)) (ratR.mul t t)) _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ p1)) (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ p2)))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ p3)) (ratO.mul_nonneg _ _ f0 (TwistGap.sq0 ratR ratO t)))) ?_) (R2aAbs.leq ratR ratO _ _ q4.symm)
  dsimp only [n2]
  lib_ring

/-- **the shift given by the configuration** -/
def sh (y : Nat × Bx i j → H4 Q) (l : Nat) : Q := pick (sy T (tB' i v0 j v1 v2 v3) y l) (n1 S (fun a => (y a).v.z) (l - T.b)) (Nat.decLt l T.b)

/-- **the action at a point of the grid** -/
theorem act (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one) (x : Nat → Q) (t : Q) (t0 : ratO.le ratR.zero t)
    (hx : ∀ l, ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) (w : Nat × Bx i j → Q) (hw : ∀ a, ratR.mul (sv ratR (mv S v0 v1 v2 v3 x a)) (w a) = ratR.one) (w0 : ∀ a, ratO.le ratR.zero (w a))
    (y : Nat × Bx i j → H4 Q) (y1 : ∀ d z, Tz T d z → (y (d, z)).v = ⟨ratR.zero, ratR.zero, ratR.zero⟩) (s : Q) (u : ∀ a, TwistGap.qn ratR (y a) = ratR.one)
    (hs : ∀ a, PlaqMove.Nb ratR ratO (CurlMove.m1 ratR (y a)) s) (s0 : ratO.le ratR.zero s) :
    ab ratR ratO (ratR.add (sm ratR (dfp ratR (fun a => tt ratR (tB' i v0 j v1 v2 v3 a.1 a.2)) (BoxNear.gg ratR (mv S v0 v1 v2 v3 x) w y)) (PL (nB i j) (lb i j) D6))
      (ratR.neg (F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l)))))
      (ratR.mul (cN ratR (PL (nB i j) (lb i j) D6).length) (BoxNear.ee ratR t s)) := by
  have B := BoxNear.box i j v0 v1 v2 v3 h0 h1 h2 h3 (mv S v0 v1 v2 v3 x) w t hw w0 t0 (mv_n S v0 v1 v2 v3 h0 h1 h2 h3 x t hx) y s u hs s0
  have C1 : ∀ v : Q × Q, n2 ratR v = ratR.one → PowTree.C1 (pm ratR v v) := fun v h => by
    have q := n2_m v v
    rw [h, ratR.one_mul] at q
    exact q
  have ux : ∀ d z, Tz T d z → (y (d, z)).v.x = ratR.zero ∧ (y (d, z)).v.y = ratR.zero ∧ (y (d, z)).v.z = ratR.zero := fun d z h => by
    rw [y1 d z h]
    exact ⟨rfl, rfl, rfl⟩
  have p1 : cB (s := sd (S1 i j) (S1 i j)) (bU i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) 4 (Aw (tB' i v0 j v1 v2 v3) (fun a => BoxNear.up ratR (mv S v0 v1 v2 v3 x a) (y a))) =
      cB (s := sd (S1 i j) (S1 i j)) (bU i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) 4 (fB T (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l))) := by
    refine cb_x (sm_d (S1_sm i j) (S1_sm i j)) _ (bR i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) (BoxShift.box i j _ _ _ _ (C1 v0 h0) (C1 v1 h1) (C1 v2 h2) (C1 v3 h3)).1.ob 4 _ _ (fun d hd k => ?_)
    refine (plane T (tB' i v0 j v1 v2 v3) (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3) x y (fun d z h => ⟨(ux d z h).1, (ux d z h).2.1⟩) (mv S v0 v1 v2 v3 x) (fun _ => rfl) (fun _ => rfl) d hd k).trans ?_
    refine fB_x T _ _ (fun l hl => congrArg (ratR.add (x l)) ?_) d hd k
    exact (pick_t _ _ hl _).symm
  have p2 : cB (s := sd (S1 i j) (S1 i j)) (bU i u1 j u1 u1 u1) 4 (Az (fun a => BoxNear.ax ratR (mv S v0 v1 v2 v3 x a) (y a))) = cB (s := S1 i j) (tU (nB i j)) 4 (gB S (ca T (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l)))) := by
    have e : ∀ a : Nat × Bx i j, BoxNear.ax ratR (mv S v0 v1 v2 v3 x a) (y a) = ratR.add (gB S (ca T x) a.1 a.2) (y a).v.z := fun a => congrArg (fun t => ratR.add t (y a).v.z) (two_hf _)
    refine (axis S _ (fun d z h => ?_)).trans (cb_x (S1_sm i j) _ _ (ob_1 i j) 4 _ _ (fun d hd z => gB_x S _ _ (fun l hl => ?_) d hd z))
    · rw [e, (ux d z h).2.2]
      dsimp only
      rw [gB_0 S _ d z h]
      lib_ring
    · refine (e _).trans ?_
      refine congr (congrArg ratR.add (nb_gB S (ca T x) l hl)) ?_
      have q : sh S v0 v1 v2 v3 y (T.b + l) = n1 S (fun a => (y a).v.z) (T.b + l - T.b) := pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right _ _)) _
      rw [PivCat.sb_ad] at q
      exact q.symm
  have q : F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l)) =
      ratR.add (cB (s := sd (S1 i j) (S1 i j)) (bU i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) 4 (Aw (tB' i v0 j v1 v2 v3) (fun a => BoxNear.up ratR (mv S v0 v1 v2 v3 x a) (y a))))
        (cB (s := sd (S1 i j) (S1 i j)) (bU i u1 j u1 u1 u1) 4 (Az (fun a => BoxNear.ax ratR (mv S v0 v1 v2 v3 x a) (y a)))) := (congr (congrArg ratR.add p1) p2).symm
  rw [q]
  exact B
end

end GridBox
#print axioms GridBox.gB_x
#print axioms GridBox.mass
#print axioms GridBox.piv
#print axioms GridBox.n2_m
#print axioms GridBox.n2_c
#print axioms GridBox.cj_n
#print axioms GridBox.mv_n
#print axioms GridBox.act
