/-
  ym/CurvBox — T45, CL1-b3 (Band0, region of BandP, step 47m-15da): **the form of the box as a sum of squares of the curls of the plaquettes, and the shift which absorbs any curvature**.
  The box, the numbers x of the point of the grid and the motion mv x are those of ym/GridBox; cx x is the coordinate 2 mv x of the moved links.
    sh_1     the configuration 1 gives no shift
    form     **F0(x) = Σ_q |lq(cx x)_q|²** over the plaquettes q of the box
    lin_cx   cx is linear in the numbers of the point
    pl_c     the sum over the plaquettes sees the four directions only
    curved   **for every function f of the plaquettes there is a shift σ with FF μ (x + σ) ≤ Σ_q |lq(cx x)_q + f_q|² + μ |x|² for all x**
  With ym/BaseCrv this gives the Gaussian weight round a configuration which is not flat.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxUp
import ym.BoxTurn
import ym.LinNum

namespace CurvBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qn)
open SheetSum (qa qo)
open OrthSys OpHodge SiteForm GaugeLow HalfOb BoxShift SiteOrd TreeAll FreeLnk AxOne GridBox
open PivAdd (PD)
open PivFun (Is su)
open ModeSum (su_ext su_add su_mul)
open BoxPiv (pick pick_t pick_f)
open RootLow (cj)
open TorCurl (pm pc n2 tt pl)
open BoxAt (u1 nB tB')
open BoxPlq (PL D6 lb Aw Az q1 sm_PL)
open GaussSum (sm)
open CurlMove (m1 plq)
open FixBase (lq fq z0)
open LinNum (Ln LH ln_e ln_0 ln_a ln_c ln_at)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (v0 v1 v2 v3 : Q × Q)

/-- the configuration 1 -/
def y1 (_ : Nat × Bx i j) : H4 Q := qo ratR

/-- **the configuration 1 gives no shift** -/
theorem sh_1 (l : Nat) : sh S v0 v1 v2 v3 y1 l = ratR.zero := by
  unfold sh
  cases Nat.decLt l T.b with
  | isFalse h => rfl
  | isTrue h =>
    show BoxPlq.mk (fun z => pm ratR (pm ratR (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z)) (ratR.zero, ratR.zero)) (Kr T.v T.κ (T.t2 (T.v + T.v + l))) = ratR.zero
    cases Kr T.v T.κ (T.t2 (T.v + T.v + l)) with
    | inl z =>
      show ratR.add (ratR.mul (pm ratR (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z)).1 ratR.zero) (ratR.neg (ratR.mul (pm ratR (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z)).2 ratR.zero)) = ratR.zero
      generalize pm ratR (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) = p
      lib_ring
    | inr z =>
      show ratR.add (ratR.mul (pm ratR (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z)).1 ratR.zero) (ratR.mul (pm ratR (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z)).2 ratR.zero) = ratR.zero
      generalize pm ratR (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) (tB' i v0 j v1 v2 v3 (T.t1 (T.v + T.v + l)) z) = p
      lib_ring

variable (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)

include h0 h1 h2 h3 in
/-- the form as the sum of the two curl forms, from the proof of ym/GridBox -/
theorem two (x : Nat → Q) (y : Nat × Bx i j → H4 Q) (hy : ∀ d z, Tz T d z → (y (d, z)).v = ⟨ratR.zero, ratR.zero, ratR.zero⟩) :
    F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y l)) =
      ratR.add (cB (s := sd (S1 i j) (S1 i j)) (bU i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3)) 4 (Aw (tB' i v0 j v1 v2 v3) (fun a => BoxNear.up ratR (mv S v0 v1 v2 v3 x a) (y a))))
        (cB (s := sd (S1 i j) (S1 i j)) (bU i u1 j u1 u1 u1) 4 (Az (fun a => BoxNear.ax ratR (mv S v0 v1 v2 v3 x a) (y a)))) := by
  have C1 : ∀ v : Q × Q, n2 ratR v = ratR.one → PowTree.C1 (pm ratR v v) := fun v h => by
    have q := n2_m v v
    rw [h, ratR.one_mul] at q
    exact q
  have ux : ∀ d z, Tz T d z → (y (d, z)).v.x = ratR.zero ∧ (y (d, z)).v.y = ratR.zero ∧ (y (d, z)).v.z = ratR.zero := fun d z h => by
    rw [hy d z h]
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
  exact (congr (congrArg ratR.add p1) p2).symm

/-- **the coordinate of the moved links** -/
def cx (x : Nat → Q) (a : Nat × Bx i j) : H4 Q := pl ratR (BoxNear.up ratR (mv S v0 v1 v2 v3 x a) (qo ratR)) (BoxNear.ax ratR (mv S v0 v1 v2 v3 x a) (qo ratR))

/-- the base -/
def tb (i j : Nat) (v0 v1 v2 v3 : Q × Q) (a : Nat × Bx i j) : H4 Q := tt ratR (tB' i v0 j v1 v2 v3 a.1 a.2)

theorem qa_z (x : H4 Q) : qa ratR x (z0 ratR) = x := by
  cases x with | mk x0 v =>
  cases v
  apply SheetSum.h4_ext <;> (dsimp only [qa, z0, TwistGap.ad]; lib_ring)

variable (μ : Q) (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))

include h0 h1 h2 h3 in
/-- the base is flat -/
theorem fl (q : (Nat × Bx i j) × (Nat × Bx i j) × (Nat × Bx i j) × (Nat × Bx i j)) (hq : q ∈ PL (nB i j) (lb i j) D6) : m1 ratR (plq ratR (tb i j v0 v1 v2 v3) q) = z0 ratR :=
  BoxNear.flat ratR (fun a : Nat × Bx i j => tB' i v0 j v1 v2 v3 a.1 a.2) (fun a => BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 a.1 a.2) q
    (BoxPlq.PL_mem (nB i j) (lb i j) (fun q => pm ratR (tB' i v0 j v1 v2 v3 q.1.1 q.1.2) (tB' i v0 j v1 v2 v3 q.2.1.1 q.2.1.2) = pm ratR (tB' i v0 j v1 v2 v3 q.2.2.2.1 q.2.2.2.2) (tB' i v0 j v1 v2 v3 q.2.2.1.1 q.2.2.1.2)) (fun d z => (BoxAt.flat i v0 j v1 v2 v3 d.1 d.2 z).2) D6 q hq)

include h0 h1 h2 h3 hE in
/-- **the form as a sum of squares** -/
theorem form (x : Nat → Q) : F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) x = sm ratR (fun q => qn ratR (lq ratR (tb i j v0 v1 v2 v3) (cx S v0 v1 v2 v3 x) q)) (PL (nB i j) (lb i j) D6) := by
  have a := two S v0 v1 v2 v3 h0 h1 h2 h3 x y1 (fun _ _ _ => rfl)
  rw [BoxUp.see S _ _ _ _ μ E hE (fun l => ratR.add (x l) (sh S v0 v1 v2 v3 y1 l)) x (fun l _ => by
    rw [sh_1]
    generalize x l = t
    lib_ring)] at a
  rw [a, ← BoxPlq.box i j v0 v1 v2 v3 h0 h1 h2 h3 (fun a => BoxNear.up ratR (mv S v0 v1 v2 v3 x a) (y1 a)) (fun a => BoxNear.ax ratR (mv S v0 v1 v2 v3 x a) (y1 a))]
  refine BoxTurn.sm_cm _ _ _ (fun q hq => ?_)
  show qn ratR (qa ratR (lq ratR (tb i j v0 v1 v2 v3) (cx S v0 v1 v2 v3 x) q) (m1 ratR (plq ratR (tb i j v0 v1 v2 v3) q))) = _
  rw [fl v0 v1 v2 v3 h0 h1 h2 h3 q hq, qa_z]

/-! ## the coordinate is linear -/

/-- the numbers below n -/
def hat (n : Nat) (x : Nat → Q) (l : Nat) : Q := pick (x l) ratR.zero (Nat.decLt l n)

theorem ln_h (n l : Nat) : Ln n (fun x => hat n x l) := by
  cases Nat.lt_or_ge l n with
  | inl q => exact ln_e n _ _ (ln_at l n q) (fun x => pick_t _ _ q _)
  | inr q => exact ln_e n _ _ (ln_0 n) (fun x => pick_f _ _ (Nat.not_lt_of_ge q) _)

theorem ln_cj (n a : Nat) (B : (Nat → Q) → Nat → Q) (h : ∀ l, Ln n (fun x => B x l)) (l : Nat) : Ln n (fun x => cj a (fun _ => ratR.zero) (B x) l) := by
  unfold cj
  cases Nat.decLt l a with
  | isTrue _ => exact ln_0 n
  | isFalse _ => exact h (l - a)

/-- **the coordinate is linear in the point** -/
theorem lin_cx (n : Nat) (a : Nat × Bx i j) : LH n (fun x => cx S v0 v1 v2 v3 (hat n x) a) := by
  have q1 : Ln n (fun x => (pf T (hat n x) a).1) := ln_cj n _ _ (fun l => ln_h n l) _
  have q2 : Ln n (fun x => (pf T (hat n x) a).2) := ln_cj n _ _ (fun l => ln_h n l) _
  have q3 : Ln n (fun x => gB S (ca T (hat n x)) a.1 a.2) := ln_cj n _ _ (fun l => ln_h n (T.b + l)) _
  have z : ∀ t, ratR.add t ratR.zero = t := fun t => by lib_ring
  refine ⟨ln_0 n, ?_, ?_, ?_⟩
  · refine ln_e n _ _ (ln_a n _ _ (ln_c n (pc ratR (pm ratR (tB' i v0 j v1 v2 v3 a.1 a.2) (tB' i v0 j v1 v2 v3 a.1 a.2))).1 _ q1) (ln_c n (ratR.neg (pc ratR (pm ratR (tB' i v0 j v1 v2 v3 a.1 a.2) (tB' i v0 j v1 v2 v3 a.1 a.2))).2) _ q2)) (fun x => ?_)
    refine ((z _).trans (two_hf _)).trans ?_
    show ratR.add (ratR.mul _ _) (ratR.neg (ratR.mul _ _)) = _
    generalize pc ratR (pm ratR (tB' i v0 j v1 v2 v3 a.1 a.2) (tB' i v0 j v1 v2 v3 a.1 a.2)) = p
    generalize pf T (hat n x) a = q
    lib_ring
  · refine ln_e n _ _ (ln_a n _ _ (ln_c n (pc ratR (pm ratR (tB' i v0 j v1 v2 v3 a.1 a.2) (tB' i v0 j v1 v2 v3 a.1 a.2))).1 _ q2) (ln_c n (pc ratR (pm ratR (tB' i v0 j v1 v2 v3 a.1 a.2) (tB' i v0 j v1 v2 v3 a.1 a.2))).2 _ q1)) (fun x => ?_)
    refine ((z _).trans (two_hf _)).trans ?_
    show ratR.add (ratR.mul _ _) (ratR.mul _ _) = _
    generalize pc ratR (pm ratR (tB' i v0 j v1 v2 v3 a.1 a.2) (tB' i v0 j v1 v2 v3 a.1 a.2)) = p
    generalize pf T (hat n x) a = q
    lib_ring
  · exact ln_e n _ _ q3 (fun x => (z _).trans (two_hf _))

/-- the coordinate sees the numbers below T.b + S.b -/
theorem cx_h (x : Nat → Q) (d : Nat) (hd : d < 4) (z : Bx i j) : cx S v0 v1 v2 v3 (hat (T.b + S.b) x) (d, z) = cx S v0 v1 v2 v3 x (d, z) := by
  have e1 : ∀ k, fB T (hat (T.b + S.b) x) d k = fB T x d k := fB_x T _ _ (fun l hl => pick_t _ _ (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _)) _) d hd
  have e2 : gB S (ca T (hat (T.b + S.b) x)) d z = gB S (ca T x) d z := gB_x S _ _ (fun l hl => pick_t _ _ (Nat.add_lt_add_left hl _) _) d hd z
  have e3 : pf T (hat (T.b + S.b) x) (d, z) = pf T x (d, z) := Prod.ext (e1 (Sum.inl z)) (e1 (Sum.inr z))
  unfold cx mv
  dsimp only
  rw [e3, e2]

/-- **the plaquettes see the four directions** -/
theorem pl_c (x : Nat → Q) (G : (Nat × Bx i j) × (Nat × Bx i j) × (Nat × Bx i j) × (Nat × Bx i j) → H4 Q) :
    sm ratR (fun q => qn ratR (qa ratR (lq ratR (tb i j v0 v1 v2 v3) (cx S v0 v1 v2 v3 (hat (T.b + S.b) x)) q) (G q))) (PL (nB i j) (lb i j) D6) =
      sm ratR (fun q => qn ratR (qa ratR (lq ratR (tb i j v0 v1 v2 v3) (cx S v0 v1 v2 v3 x) q) (G q))) (PL (nB i j) (lb i j) D6) := by
  rw [sm_PL, sm_PL]
  refine BoxTurn.sm_cm _ _ _ (fun d hd => BoxPlq.sm_ex _ _ (fun z => ?_) _)
  obtain ⟨k1, k2⟩ := BoxTurn.d6 d hd
  unfold q1 lq
  dsimp only
  rw [cx_h S v0 v1 v2 v3 x d.1 k1, cx_h S v0 v1 v2 v3 x d.2 k2, cx_h S v0 v1 v2 v3 x d.1 k1, cx_h S v0 v1 v2 v3 x d.2 k2]

include h0 h1 h2 h3 hE in
/-- **any curvature is absorbed by a shift** -/
theorem curved (μ0 : ratO.le ratR.zero μ) (G : (Nat × Bx i j) × (Nat × Bx i j) × (Nat × Bx i j) × (Nat × Bx i j) → H4 Q) :
    ∃ σ : Nat → Q, ∀ x : Nat → Q, ratO.le (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (fun l => ratR.add (x l) (σ l)))
      (ratR.add (sm ratR (fun q => qn ratR (qa ratR (lq ratR (tb i j v0 v1 v2 v3) (cx S v0 v1 v2 v3 x) q) (G q))) (PL (nB i j) (lb i j) D6)) (ratR.mul μ (su (T.b + S.b) (fun l => ratR.mul (x l) (x l))))) := by
  obtain ⟨σ, h⟩ := LinNum.curv (T.b + S.b) E _ (fun x => ratR.mul μ (su (T.b + S.b) (fun l => ratR.mul (x l) (x l)))) hE (PL (nB i j) (lb i j) D6)
    (fun q x => lq ratR (tb i j v0 v1 v2 v3) (cx S v0 v1 v2 v3 (hat (T.b + S.b) x)) q) (fun q => LinNum.lh_lq (T.b + S.b) _ _ (lin_cx S v0 v1 v2 v3 (T.b + S.b)) q) G
    (fun x => by
      rw [GridBox.mass]
      refine congrArg (fun t => ratR.add t _) ?_
      rw [BoxUp.see S _ _ _ _ μ E hE x (hat (T.b + S.b) x) (fun l hl => (pick_t _ _ hl _).symm)]
      exact form S v0 v1 v2 v3 h0 h1 h2 h3 μ E hE _)
    (fun x => ratO.mul_nonneg _ _ μ0 (ModeSum.su_nn _ _ (fun l _ => TwistGap.sq0 ratR ratO (x l))))
  refine ⟨σ, fun x => ?_⟩
  have q := h x
  rw [pl_c] at q
  exact q
end

end CurvBox
#print axioms CurvBox.sh_1
#print axioms CurvBox.two
#print axioms CurvBox.qa_z
#print axioms CurvBox.fl
#print axioms CurvBox.form
#print axioms CurvBox.ln_h
#print axioms CurvBox.ln_cj
#print axioms CurvBox.lin_cx
#print axioms CurvBox.cx_h
#print axioms CurvBox.pl_c
#print axioms CurvBox.curved
