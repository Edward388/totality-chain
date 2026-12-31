/-
  ym/FormNear — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 1): the form of a slice at two
  backgrounds.
    fo_ex, gt_ex   the terms of the form are the squares of the vectors form and tf of ym/TreeCurl and ym/KTree: no part along 1
    ex             **Q0(w) = Σ_l |v − v' − κ + B'·κ'|² + Σ_p |curl v|² + Σ_p |curl' v'|²**
    rot_d          |g·a − h·a|² ≤ 4 |g − h|² |a|² for unit g, h
    prod_d         |a b − a' b'|² ≤ 2 |a − a'|² + 2 |b − b'|²
    near           **if the links, the products of three sides and the plaquettes of two backgrounds differ by at most ε (squared), then
                   s Q0¹ ≤ (s + s² + (1 + s) ε E) Q0 for every s ≥ 0**, E from the side of the box
  The first background has to have plaquettes near 1, the second one is only unitary.  E contains the number of the links, so this compares nearby
  holonomies in one box; it is no bound uniform in the box.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FormCo

namespace FormNear

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr ad ng)
open SheetSum (qo qa qg)
open RectStokes
open SU2Char (cN)
open PlaqBack (fo rd)
open CurlMove (m1 plq)
open LinkAbs (gt)
open GaussSum (sm sm_app)
open AffSq (Q0 z0)
open LineGap (db)
open TwistBox (fm mem_fm rg rg_lt)
open BoxKer (Tr si up3 In pl3 cu up3_in sts3 sts3_in)
open SliceTree (nu pc Pb Lb sL tL sL_nu tL_nu)
open AdGap (rot df3)
open TreeCurl (o3 sq2 form)
open KTree (tf)
open FormGap (Qs Cy Cz)
open FormCo (fld fld_0 fld_lo fld_hi nl Yc Yd Kc Fc)

/-! ## the terms of the form -/

theorem cjw (x y : H4 Q) (ux : qn ratR x = ratR.one) (h : y.w = ratR.one) : (cj ratR x y).w = ratR.one := by
  have e : (cj ratR x y).w = ratR.mul (qn ratR x) y.w := by
    cases x with | mk x0 v =>
    cases v
    cases y with | mk y0 v =>
    cases v
    dsimp only [RectStokes.cj, TwistGap.qn, TwistGap.nr, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring
  rw [e, ux, h, ratR.one_mul]

theorem m1w (h : H4 Q) (e : h.w = ratR.one) : (m1 ratR h).w = ratR.zero := by
  show ratR.add h.w (ratR.neg ratR.one) = ratR.zero
  rw [e]
  lib_ring

/-- the square of a vector -/
theorem q_v (h : H4 Q) (e : h.w = ratR.zero) : qn ratR h = nr ratR h.v := by
  cases h with | mk w v =>
  cases v
  have e' : w = ratR.zero := e
  rw [e']
  dsimp only [TwistGap.qn, TwistGap.nr, TwistGap.dot]
  lib_ring

/-- the curl at a plaquette -/
def fp (B : Nat → H4 Q) (v : Nat → V3 Q) (p : Nat × Nat × Nat × Nat) : V3 Q :=
  form (B p.1) (qm ratR (qm ratR (B p.1) (B p.2.1)) (qc ratR (B p.2.2.1))) (plq ratR B p) (v p.1) (v p.2.1) (v p.2.2.1) (v p.2.2.2)

theorem fo_w (B y : Nat → H4 Q) (uB : ∀ l, qn ratR (B l) = ratR.one) (h : ∀ l, (y l).w = ratR.one) (p : Nat × Nat × Nat × Nat) :
    (fo ratR B (rd ratR B y) p).w = (m1 ratR (plq ratR B p)).w := by
  rw [LinkGap.fo_y B y uB p]
  have uW : qn ratR (qm ratR (qm ratR (B p.1) (B p.2.1)) (qc ratR (B p.2.2.1))) = ratR.one :=
    un_mul ratR _ _ (un_mul ratR _ _ (uB _) (uB _)) ((qn_qc ratR _).trans (uB _))
  show ratR.add (ratR.add (ratR.add (ratR.add (m1 ratR (y p.1)).w (m1 ratR (cj ratR (B p.1) (y p.2.1))).w)
    (m1 ratR (cj ratR (qm ratR (qm ratR (B p.1) (B p.2.1)) (qc ratR (B p.2.2.1))) (qc ratR (y p.2.2.1)))).w)
    (m1 ratR (cj ratR (plq ratR B p) (qc ratR (y p.2.2.2)))).w) (m1 ratR (plq ratR B p)).w = _
  rw [m1w _ (h _), m1w _ (cjw _ _ (uB _) (h _)), m1w _ (cjw _ (qc ratR (y p.2.2.1)) uW (h _)), m1w _ (cjw _ (qc ratR (y p.2.2.2)) (PlaqBack.plq_un ratR B uB p) (h _))]
  generalize (m1 ratR (plq ratR B p)).w = x
  lib_ring

/-- **a plaquette** -/
theorem fo_ex (B y y0 : Nat → H4 Q) (uB : ∀ l, qn ratR (B l) = ratR.one) (h : ∀ l, (y l).w = ratR.one) (h0 : ∀ l, y0 l = qo ratR) (p : Nat × Nat × Nat × Nat) :
    qn ratR (qa ratR (fo ratR B (rd ratR B y) p) (qg ratR (fo ratR B (rd ratR B y0) p))) = nr ratR (fp B (fun l => (y l).v) p) := by
  have e : fo ratR B (rd ratR B y0) p = fo ratR B (rd ratR B (fun _ => qo ratR)) p := FormGap.fo_cg B _ _ (fun l => by
    show cj ratR (qc ratR (B l)) (y0 l) = cj ratR (qc ratR (B l)) (qo ratR)
    rw [h0 l]) p
  rw [e, q_v _ (by
    show ratR.add (fo ratR B (rd ratR B y) p).w (ratR.neg (fo ratR B (rd ratR B (fun _ => qo ratR)) p).w) = ratR.zero
    rw [fo_w B y uB h p, fo_w B (fun _ => qo ratR) uB (fun _ => rfl) p]
    generalize (m1 ratR (plq ratR B p)).w = x
    lib_ring), TreeCurl.fo_form B y uB p]
  rfl

theorem gt_w (k y' k' B' y B : H4 Q) (uB' : qn ratR B' = ratR.one) (h1 : k.w = ratR.one) (h2 : y'.w = ratR.one) (h3 : k'.w = ratR.one) (h4 : y.w = ratR.one) :
    (gt ratR k y' k' B' y B).w = ratR.neg (m1 ratR (qm ratR B' (qc ratR B))).w := by
  show ratR.add (ratR.add (m1 ratR y).w (ratR.neg (ratR.add (ratR.add (ratR.add ratR.zero (m1 ratR k).w) (m1 ratR y').w) (m1 ratR (cj ratR B' (qc ratR k'))).w)))
    (ratR.neg (m1 ratR (qm ratR B' (qc ratR B))).w) = _
  rw [m1w _ h4, m1w _ h1, m1w _ h2, m1w _ (cjw _ (qc ratR k') uB' h3)]
  generalize (m1 ratR (qm ratR B' (qc ratR B))).w = x
  lib_ring

/-- **a time link** -/
theorem gt_ex (k y' k' B' y B : H4 Q) (uB' : qn ratR B' = ratR.one) (h1 : k.w = ratR.one) (h2 : y'.w = ratR.one) (h3 : k'.w = ratR.one) (h4 : y.w = ratR.one) :
    qn ratR (qa ratR (gt ratR k y' k' B' y B) (qg ratR (gt ratR (qo ratR) (qo ratR) (qo ratR) B' (qo ratR) B))) = nr ratR (tf B' y.v y'.v k.v k'.v) := by
  rw [q_v _ (by
    show ratR.add (gt ratR k y' k' B' y B).w (ratR.neg (gt ratR (qo ratR) (qo ratR) (qo ratR) B' (qo ratR) B).w) = ratR.zero
    rw [gt_w k y' k' B' y B uB' h1 h2 h3 h4, gt_w (qo ratR) (qo ratR) (qo ratR) B' (qo ratR) B uB' rfl rfl rfl rfl]
    generalize (m1 ratR (qm ratR B' (qc ratR B))).w = x
    lib_ring), KTree.gt_form]

theorem fld_w (lo hi o l : Nat) (w : Nat → Q) : (fld lo hi o l w).w = ratR.one := by
  unfold FormCo.fld
  cases Nat.decLt l lo with
  | isTrue _ => rfl
  | isFalse _ =>
    cases Nat.decLt l hi with
    | isTrue _ => rfl
    | isFalse _ => rfl

/-! ## the form as a sum of squares -/

section
variable (s t : Nat → Nat) (B B' : Nat → H4 Q) (y y' k : Nat → (Nat → Q) → H4 Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (w : Nat → Q)

theorem exl : Q0 (BoxAff.Fs s t B B' y y' k L P) w =
    ratR.add (sm ratR (fun l => qn ratR (qa ratR (gt ratR (k (s l) w) (y' l w) (k (t l) w) (B' l) (y l w) (B l)) (qg ratR (gt ratR (k (s l) z0) (y' l z0) (k (t l) z0) (B' l) (y l z0) (B l))))) L)
      (ratR.add (sm ratR (fun p => qn ratR (qa ratR (fo ratR B (rd ratR B (fun l => y l w)) p) (qg ratR (fo ratR B (rd ratR B (fun l => y l z0)) p)))) P)
        (sm ratR (fun p => qn ratR (qa ratR (fo ratR B' (rd ratR B' (fun l => y' l w)) p) (qg ratR (fo ratR B' (rd ratR B' (fun l => y' l z0)) p)))) P)) := by
  unfold AffSq.Q0 BoxAff.Fs
  rw [sm_app, sm_app, BoxAff.sm_mp, BoxAff.sm_mp, BoxAff.sm_mp]
  rfl

/-- the form for any fields -/
theorem exg (uB : ∀ l, qn ratR (B l) = ratR.one) (uB' : ∀ l, qn ratR (B' l) = ratR.one) (hy : ∀ l, (y l w).w = ratR.one) (hy' : ∀ l, (y' l w).w = ratR.one)
    (hk : ∀ i, (k i w).w = ratR.one) (y0 : ∀ l, y l z0 = qo ratR) (y0' : ∀ l, y' l z0 = qo ratR) (k0 : ∀ i, k i z0 = qo ratR) :
    Q0 (BoxAff.Fs s t B B' y y' k L P) w = ratR.add (sm ratR (fun l => nr ratR (tf (B' l) (y l w).v (y' l w).v (k (s l) w).v (k (t l) w).v)) L)
      (ratR.add (sm ratR (fun p => nr ratR (fp B (fun l => (y l w).v) p)) P) (sm ratR (fun p => nr ratR (fp B' (fun l => (y' l w).v) p)) P)) := by
  have a1 := CellLoss.sm_cg ratR (fun p => qn ratR (qa ratR (fo ratR B (rd ratR B (fun l => y l w)) p) (qg ratR (fo ratR B (rd ratR B (fun l => y l z0)) p))))
    (fun p => nr ratR (fp B (fun l => (y l w).v) p)) (fun p => fo_ex B (fun l => y l w) (fun l => y l z0) uB hy y0 p) P
  have a2 := CellLoss.sm_cg ratR (fun p => qn ratR (qa ratR (fo ratR B' (rd ratR B' (fun l => y' l w)) p) (qg ratR (fo ratR B' (rd ratR B' (fun l => y' l z0)) p))))
    (fun p => nr ratR (fp B' (fun l => (y' l w).v) p)) (fun p => fo_ex B' (fun l => y' l w) (fun l => y' l z0) uB' hy' y0' p) P
  have a3 := CellLoss.sm_cg ratR (fun l => qn ratR (qa ratR (gt ratR (k (s l) w) (y' l w) (k (t l) w) (B' l) (y l w) (B l)) (qg ratR (gt ratR (k (s l) z0) (y' l z0) (k (t l) z0) (B' l) (y l z0) (B l)))))
    (fun l => nr ratR (tf (B' l) (y l w).v (y' l w).v (k (s l) w).v (k (t l) w).v)) (fun l => by
      show qn ratR (qa ratR (gt ratR (k (s l) w) (y' l w) (k (t l) w) (B' l) (y l w) (B l)) (qg ratR (gt ratR (k (s l) z0) (y' l z0) (k (t l) z0) (B' l) (y l z0) (B l)))) = _
      rw [k0, k0, y0', y0]
      exact gt_ex _ _ _ _ _ _ (uB' l) (hk _) (hy' _) (hk _) (hy _)) L
  rw [exl, a1, a2, a3]
end

section
variable (q m : Nat) (w : Nat → Q)

/-- the time links -/
def Tl (B' : Nat → H4 Q) (l : Nat) : V3 Q := tf (B' l) (Yc m l w).v (Yd m l w).v (Kc m (sL (cu (q + 1)) m l) w).v (Kc m (tL (cu (q + 1)) m l) w).v
/-- the squares -/
def Qe (B B' : Nat → H4 Q) : Q := ratR.add (sm ratR (fun l => nr ratR (Tl q m w B' l)) (Lb (cu (q + 1)) m))
  (ratR.add (sm ratR (fun p => nr ratR (fp B (fun l => (Yc m l w).v) p)) (Pb (cu (q + 1)) m)) (sm ratR (fun p => nr ratR (fp B' (fun l => (Yd m l w).v) p)) (Pb (cu (q + 1)) m)))

/-- **the form is a sum of squares of linear functions** -/
theorem ex (B B' : Nat → H4 Q) (uB : ∀ l, qn ratR (B l) = ratR.one) (uB' : ∀ l, qn ratR (B' l) = ratR.one) : Q0 (Fc q m B B') w = Qe q m w B B' := by
  unfold FormCo.Fc Qe Tl
  exact exg _ _ B B' (Yc m) (Yd m) (Kc m) _ _ w uB uB' (fun l => fld_w _ _ _ l w) (fun l => fld_w _ _ _ l w) (fun l => fld_w _ _ _ l w)
    (fun l => fld_0 _ _ _ l) (fun l => fld_0 _ _ _ l) (fun l => fld_0 _ _ _ l)
end

/-! ## two backgrounds -/

/-- the difference of two quaternions, squared -/
def dq (a b : H4 Q) : Q := qn ratR (qa ratR a (qg ratR b))

theorem two (a b : H4 Q) : ratO.le (qn ratR (qa ratR a b)) (ratR.add (db (qn ratR a)) (db (qn ratR b))) :=
  of_cert ratR ratO _ _ _ (PlaqQuad.qn0 ratR ratO (qa ratR a (qg ratR b))) (by
    cases a with | mk a0 v =>
    cases v
    cases b with | mk b0 v =>
    cases v
    dsimp only [LineGap.db, SheetSum.qa, SheetSum.qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring)

/-- **a product of two factors** -/
theorem prod_d (a b a' b' : H4 Q) (ub : qn ratR b = ratR.one) (ua : qn ratR a' = ratR.one) : ratO.le (dq (qm ratR a b) (qm ratR a' b')) (ratR.add (db (dq a a')) (db (dq b b'))) := by
  have e : qa ratR (qm ratR a b) (qg ratR (qm ratR a' b')) = qa ratR (qm ratR (qa ratR a (qg ratR a')) b) (qm ratR a' (qa ratR b (qg ratR b'))) := by
    apply SheetSum.h4_ext <;>
    · cases a with | mk a0 v =>
      cases v
      cases b with | mk b0 v =>
      cases v
      cases a' with | mk c0 v =>
      cases v
      cases b' with | mk d0 v =>
      cases v
      dsimp only [SheetSum.qa, SheetSum.qg, TwistGap.qm, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
      lib_ring
  have t := two (qm ratR (qa ratR a (qg ratR a')) b) (qm ratR a' (qa ratR b (qg ratR b')))
  rw [SheetSum.qn_mul, SheetSum.qn_mul, ub, ua] at t
  unfold dq
  rw [e]
  refine ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_)
  unfold LineGap.db
  generalize qn ratR (qa ratR a (qg ratR a')) = x
  generalize qn ratR (qa ratR b (qg ratR b')) = y
  lib_ring

theorem dq_qc (a b : H4 Q) : dq (qc ratR a) (qc ratR b) = dq a b := by
  unfold dq
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 v =>
  cases v
  dsimp only [SheetSum.qa, SheetSum.qg, TwistGap.qn, TwistGap.nr, TwistGap.qc, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  lib_ring

/-- **a rotation** -/
theorem rot_d (g h : H4 Q) (ug : qn ratR g = ratR.one) (uh : qn ratR h = ratR.one) (a : V3 Q) :
    ratO.le (nr ratR (df3 ratR (rot ratR g a) (rot ratR h a))) (ratR.mul (db (db (dq g h))) (nr ratR a)) := by
  have p := prod_d (qm ratR g ⟨ratR.zero, a⟩) (qc ratR g) (qm ratR h ⟨ratR.zero, a⟩) (qc ratR h) ((qn_qc ratR g).trans ug)
  have n := FormGap.nrq (qa ratR (cj ratR g ⟨ratR.zero, a⟩) (qg ratR (cj ratR h ⟨ratR.zero, a⟩)))
  have e1 : qa ratR (qm ratR g ⟨ratR.zero, a⟩) (qg ratR (qm ratR h ⟨ratR.zero, a⟩)) = qm ratR (qa ratR g (qg ratR h)) ⟨ratR.zero, a⟩ := by
    apply SheetSum.h4_ext <;>
    · cases g with | mk a0 v =>
      cases v
      cases h with | mk b0 v =>
      cases v
      cases a
      dsimp only [SheetSum.qa, SheetSum.qg, TwistGap.qm, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
      lib_ring
  have e2 : qn ratR (⟨ratR.zero, a⟩ : H4 Q) = nr ratR a := q_v _ rfl
  -- the factor h a has the length of a, so the estimate is done by hand
  have e : qa ratR (cj ratR g ⟨ratR.zero, a⟩) (qg ratR (cj ratR h ⟨ratR.zero, a⟩)) =
      qa ratR (qm ratR (qm ratR (qa ratR g (qg ratR h)) ⟨ratR.zero, a⟩) (qc ratR g)) (qm ratR (qm ratR h ⟨ratR.zero, a⟩) (qa ratR (qc ratR g) (qg ratR (qc ratR h)))) := by
    rw [← e1]
    unfold RectStokes.cj
    generalize qm ratR g ⟨ratR.zero, a⟩ = x
    generalize qm ratR h ⟨ratR.zero, a⟩ = y
    generalize qc ratR g = u
    generalize qc ratR h = v
    apply SheetSum.h4_ext <;>
    · cases x with | mk a0 v' =>
      cases v'
      cases y with | mk b0 v' =>
      cases v'
      cases u with | mk c0 v' =>
      cases v'
      cases v with | mk d0 v' =>
      cases v'
      dsimp only [SheetSum.qa, SheetSum.qg, TwistGap.qm, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
      lib_ring
  have t := two (qm ratR (qm ratR (qa ratR g (qg ratR h)) ⟨ratR.zero, a⟩) (qc ratR g)) (qm ratR (qm ratR h ⟨ratR.zero, a⟩) (qa ratR (qc ratR g) (qg ratR (qc ratR h))))
  rw [← e, SheetSum.qn_mul, SheetSum.qn_mul, SheetSum.qn_mul, SheetSum.qn_mul, e2, qn_qc, ug, uh] at t
  have d := dq_qc g h
  unfold dq at d
  rw [d] at t
  refine ratO.le_trans _ _ _ n (ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_))
  unfold dq LineGap.db
  generalize qn ratR (qa ratR g (qg ratR h)) = x
  generalize nr ratR a = y
  lib_ring

/-- the square of a sum of vectors -/
theorem crs (s : Q) (a b : V3 Q) : ratO.le (ratR.mul s (nr ratR b)) (ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (nr ratR a)) (ratR.mul (ratR.add ratR.one s) (nr ratR (df3 ratR b a)))) :=
  of_cert ratR ratO _ _ _ (TwistGap.nr0 ratR ratO (df3 ratR (TwistGap.sc ratR s a) (df3 ratR b a))) (by
    cases a
    cases b
    dsimp only [AdGap.df3, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring)

/-- **the curl at two backgrounds** -/
theorem form_d (x W P x' W' P' : H4 Q) (u1 : qn ratR x = ratR.one) (u2 : qn ratR W = ratR.one) (u3 : qn ratR P = ratR.one) (u1' : qn ratR x' = ratR.one)
    (u2' : qn ratR W' = ratR.one) (u3' : qn ratR P' = ratR.one) (v1 v2 v3 v4 : V3 Q) (ε N : Q) (h1 : ratO.le (dq x' x) ε) (h2 : ratO.le (dq W' W) ε) (h3 : ratO.le (dq P' P) ε)
    (n2 : ratO.le (nr ratR v2) N) (n3 : ratO.le (nr ratR v3) N) (n4 : ratO.le (nr ratR v4) N) :
    ratO.le (nr ratR (df3 ratR (form x' W' P' v1 v2 v3 v4) (form x W P v1 v2 v3 v4))) (ratR.mul (cN ratR 36) (ratR.mul ε N)) := by
  -- one term
  have one : ∀ (g h : H4 Q) (a : V3 Q), qn ratR g = ratR.one → qn ratR h = ratR.one → ratO.le (dq g h) ε → ratO.le (nr ratR a) N →
      ratO.le (nr ratR (df3 ratR (rot ratR g a) (rot ratR h a))) (db (db (ratR.mul ε N))) := fun g h a ug uh hd hn => by
    have d0 := ratO.le_trans _ _ _ (PlaqQuad.qn0 ratR ratO (qa ratR g (qg ratR h))) hd
    have c1 := ratO.mul_nonneg _ _ (TwistGap.nr0 ratR ratO a) (to_sub ratR ratO _ _ hd)
    have c2 := ratO.mul_nonneg _ _ (by
      have z := d0
      exact z) (to_sub ratR ratO _ _ hn)
    have c := nn_add ratR ratO _ _ c1 c2
    have c' := nn_add ratR ratO _ _ c c
    refine ratO.le_trans _ _ _ (rot_d g h ug uh a) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c' c') ?_)
    unfold LineGap.db
    generalize dq g h = x1
    generalize nr ratR a = x2
    lib_ring
  have a1 := to_sub ratR ratO _ _ (one x' x v2 u1' u1 h1 n2)
  have a2 := to_sub ratR ratO _ _ (one W' W v3 u2' u2 h2 n3)
  have a3 := to_sub ratR ratO _ _ (one P' P v4 u3' u3 h3 n4)
  have a := nn_add ratR ratO _ _ a1 (nn_add ratR ratO _ _ a2 a3)
  have b := nn_add ratR ratO _ _ a (nn_add ratR ratO _ _ a a)
  -- the sum of three terms
  have three : ∀ p r s : V3 Q, ratO.le (nr ratR (df3 ratR p (ad ratR r s))) (ratR.add (ratR.add (nr ratR p) (ratR.add (nr ratR r) (nr ratR s)))
      (ratR.add (ratR.add (nr ratR p) (ratR.add (nr ratR r) (nr ratR s))) (ratR.add (nr ratR p) (ratR.add (nr ratR r) (nr ratR s))))) := fun p r s =>
    of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.nr0 ratR ratO (ad ratR p r)) (nn_add ratR ratO _ _ (TwistGap.nr0 ratR ratO (ad ratR p s)) (TwistGap.nr0 ratR ratO (df3 ratR r s)))) (by
      cases p
      cases r
      cases s
      dsimp only [AdGap.df3, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
      lib_ring)
  have e : df3 ratR (form x' W' P' v1 v2 v3 v4) (form x W P v1 v2 v3 v4) =
      df3 ratR (df3 ratR (rot ratR x' v2) (rot ratR x v2)) (ad ratR (df3 ratR (rot ratR W' v3) (rot ratR W v3)) (df3 ratR (rot ratR P' v4) (rot ratR P v4))) := by
    unfold TreeCurl.form
    generalize rot ratR x' v2 = y1
    generalize rot ratR x v2 = y2
    generalize rot ratR W' v3 = y3
    generalize rot ratR W v3 = y4
    generalize rot ratR P' v4 = y5
    generalize rot ratR P v4 = y6
    apply CovGap.v3_ext <;>
    · cases v1
      cases y1
      cases y2
      cases y3
      cases y4
      cases y5
      cases y6
      dsimp only [AdGap.df3, TwistGap.ad, TwistGap.ng]
      lib_ring
  rw [e]
  refine ratO.le_trans _ _ _ (three _ _ _) (of_cert ratR ratO _ _ _ b ?_)
  unfold LineGap.db
  generalize nr ratR (df3 ratR (rot ratR x' v2) (rot ratR x v2)) = y1
  generalize nr ratR (df3 ratR (rot ratR W' v3) (rot ratR W v3)) = y2
  generalize nr ratR (df3 ratR (rot ratR P' v4) (rot ratR P v4)) = y3
  generalize ratR.mul ε N = y4
  unfold SU2Char.cN
  lib_ring

/-- **a time link at two backgrounds** -/
theorem tf_d (B B1 : H4 Q) (u : qn ratR B = ratR.one) (u1 : qn ratR B1 = ratR.one) (a a' k k' : V3 Q) (ε N : Q) (h : ratO.le (dq B1 B) ε) (n : ratO.le (nr ratR k') N) :
    ratO.le (nr ratR (df3 ratR (tf B1 a a' k k') (tf B a a' k k'))) (ratR.mul (cN ratR 36) (ratR.mul ε N)) := by
  have d0 := ratO.le_trans _ _ _ (PlaqQuad.qn0 ratR ratO (qa ratR B1 (qg ratR B))) h
  have N0 := ratO.le_trans _ _ _ (TwistGap.nr0 ratR ratO k') n
  have c := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TwistGap.nr0 ratR ratO k') (to_sub ratR ratO _ _ h)) (ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ n))
  have c' := nn_add ratR ratO _ _ c c
  have p := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO IntBox.one_nn' 32) (ratO.mul_nonneg _ _ d0 N0)
  have e : df3 ratR (tf B1 a a' k k') (tf B a a' k k') = df3 ratR (rot ratR B1 k') (rot ratR B k') := by
    unfold KTree.tf
    generalize rot ratR B1 k' = y1
    generalize rot ratR B k' = y2
    apply CovGap.v3_ext <;>
    · cases y1
      cases y2
      cases a
      cases a'
      cases k
      dsimp only [AdGap.df3, TwistGap.ad, TwistGap.ng]
      lib_ring
  rw [e]
  refine ratO.le_trans _ _ _ (rot_d B1 B u1 u k') (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c' c') p) ?_)
  unfold LineGap.db
  generalize dq B1 B = x1
  generalize nr ratR k' = x2
  unfold SU2Char.cN
  lib_ring

/-! ## the comparison -/

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (pp : Q) (p0 : ratO.le ratR.zero pp)
  (hs : ratO.le (db (db (db (db (db (ratR.mul (sq2 q) pp)))))) ratR.one) (B B' : Nat → H4 Q) (uB : ∀ l, qn ratR (B l) = ratR.one) (uB' : ∀ l, qn ratR (B' l) = ratR.one)
  (hp : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (plq ratR B p).v) pp) (hp' : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (plq ratR B' p).v) pp)
  (B1 B1' : Nat → H4 Q) (uB1 : ∀ l, qn ratR (B1 l) = ratR.one) (uB1' : ∀ l, qn ratR (B1' l) = ratR.one) (ε : Q)

/-- the product of three sides -/
def w3 (B : Nat → H4 Q) (p : Nat × Nat × Nat × Nat) : H4 Q := qm ratR (qm ratR (B p.1) (B p.2.1)) (qc ratR (B p.2.2.1))
/-- two backgrounds which are near -/
def Nr (B1 B : Nat → H4 Q) (ε : Q) : Prop := (∀ l, ratO.le (dq (B1 l) (B l)) ε) ∧ (∀ p, ratO.le (dq (w3 B1 p) (w3 B p)) ε) ∧ ∀ p, ratO.le (dq (plq ratR B1 p) (plq ratR B p)) ε

/-- the constant of the comparison -/
def Ec : Q := ratR.add (ratR.mul (cN ratR (Lb (cu (q + 1)) m).length) (ratR.mul (cN ratR 36) (Cz q)))
  (ratR.add (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) (ratR.mul (cN ratR 36) (Cy q))) (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) (ratR.mul (cN ratR 36) (Cy q))))

/-- the sides of a plaquette of the list -/
theorem sides (f : Nat → Q) (N : Q) (h : ∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (f (nu (cu (q + 1)) m z μ)) N) (p : Nat × Nat × Nat × Nat) (hpm : p ∈ Pb (cu (q + 1)) m) :
    ratO.le (f p.2.1) N ∧ ratO.le (f p.2.2.1) N ∧ ratO.le (f p.2.2.2) N := by
  obtain ⟨z, hz, h1⟩ := mem_fm _ _ _ hpm
  obtain ⟨a, ha, h2⟩ := mem_fm _ _ _ h1
  have hz' := sts3_in _ z hz
  have l : a.1 < 3 ∧ a.2 < 3 := BoxKer.pl3_all (fun a => a.1 < 3 ∧ a.2 < 3) ⟨Nat.succ_pos 2, Nat.succ_lt_succ (Nat.succ_pos 1)⟩ ⟨Nat.succ_pos 2, Nat.lt_succ_self 2⟩
    ⟨Nat.succ_lt_succ (Nat.succ_pos 1), Nat.lt_succ_self 2⟩ a ha
  cases h2 with
  | tail _ h => exact nomatch h
  | head => exact ⟨h _ (up3_in _ z hz' _) _ l.2, h _ (up3_in _ z hz' _) _ l.1, h _ hz' _ l.2⟩

include hV p0 hs uB uB' hp hp' uB1 uB1' in
/-- **the form at two backgrounds** -/
theorem near (n1 : Nr B1 B ε) (n2 : Nr B1' B' ε) (s : Q) (s0 : ratO.le ratR.zero s) (w : Nat → Q) :
    ratO.le (ratR.mul s (Q0 (Fc q m B1 B1') w)) (ratR.mul (ratR.add (ratR.add s (ratR.mul s s)) (ratR.mul (ratR.add ratR.one s) (ratR.mul ε (Ec q m)))) (Q0 (Fc q m B B') w)) := by
  obtain ⟨a, b⟩ := FormGap.points q m hV pp p0 hs B B' uB uB' (Yc m) (Yd m) (Kc m) hp hp' (fun l => fld_0 _ _ _ l) (fun l => fld_0 _ _ _ l) (fun i => fld_0 _ _ _ i) w
    (fun l h => fld_lo _ _ _ l (Nat.lt_of_lt_of_le h (Nat.le_add_right m 3)) w) (fun μ h => fld_lo _ _ _ (m + μ) (Nat.add_lt_add_left h m) w)
    (fun l h => fld_lo _ _ _ l (Nat.lt_of_lt_of_le h (Nat.le_add_right m 3)) w) (fun μ h => fld_lo _ _ _ (m + μ) (Nat.add_lt_add_left h m) w)
    (fld_hi _ _ _ m (Nat.le_refl m) w)
  have a' : ∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (nr ratR (Yc m (nu (cu (q + 1)) m z μ) w).v) (ratR.mul (Q0 (Fc q m B B') w) (Cy q)) ∧
      ratO.le (nr ratR (Yd m (nu (cu (q + 1)) m z μ) w).v) (ratR.mul (Q0 (Fc q m B B') w) (Cy q)) := a
  have b' : ∀ z, In (cu (q + 1)) z → ratO.le (nr ratR (Kc m (si (cu (q + 1)) z) w).v) (ratR.mul (Q0 (Fc q m B B') w) (Cz q)) := b
  have o1 := nn_add ratR ratO _ _ IntBox.one_nn' s0
  have uW : ∀ (X : Nat → H4 Q), (∀ l, qn ratR (X l) = ratR.one) → ∀ p, qn ratR (w3 X p) = ratR.one := fun X uX p =>
    un_mul ratR _ _ (un_mul ratR _ _ (uX _) (uX _)) ((qn_qc ratR _).trans (uX _))
  -- the plaquettes
  have pl : ∀ (X X1 : Nat → H4 Q), (∀ l, qn ratR (X l) = ratR.one) → (∀ l, qn ratR (X1 l) = ratR.one) → Nr X1 X ε → ∀ v : Nat → V3 Q,
      (∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (nr ratR (v (nu (cu (q + 1)) m z μ))) (ratR.mul (Q0 (Fc q m B B') w) (Cy q))) →
      ratO.le (ratR.mul s (sm ratR (fun p => nr ratR (fp X1 v p)) (Pb (cu (q + 1)) m))) (ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (sm ratR (fun p => nr ratR (fp X v p)) (Pb (cu (q + 1)) m)))
        (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) (ratR.mul (ratR.add ratR.one s) (ratR.mul (cN ratR 36) (ratR.mul ε (ratR.mul (Q0 (Fc q m B B') w) (Cy q))))))) :=
    fun X X1 uX uX1 n v hv => TimeQuad.sums ratR ratO (fun p => nr ratR (fp X1 v p)) (fun p => nr ratR (fp X v p)) _ _ _ _ (fun p hpm => by
      obtain ⟨c2, c3, c4⟩ := sides q m (fun l => nr ratR (v l)) _ hv p hpm
      have d := form_d (X p.1) (w3 X p) (plq ratR X p) (X1 p.1) (w3 X1 p) (plq ratR X1 p) (uX _) (uW X uX p) (PlaqBack.plq_un ratR X uX p) (uX1 _) (uW X1 uX1 p) (PlaqBack.plq_un ratR X1 uX1 p)
        (v p.1) (v p.2.1) (v p.2.2.1) (v p.2.2.2) ε _ (n.1 _) (n.2.1 p) (n.2.2 p) c2 c3 c4
      have k := ratO.mul_nonneg _ _ o1 (to_sub ratR ratO _ _ d)
      refine ratO.le_trans _ _ _ (crs s (fp X v p) (fp X1 v p)) (of_cert ratR ratO _ _ _ k ?_)
      show _ = ratR.mul (ratR.add ratR.one s) (ratR.add _ (ratR.neg (nr ratR (df3 ratR (fp X1 v p) (fp X v p)))))
      generalize nr ratR (fp X v p) = x1
      generalize nr ratR (df3 ratR (fp X1 v p) (fp X v p)) = x2
      generalize ratR.mul (cN ratR 36) (ratR.mul ε (ratR.mul (Q0 (Fc q m B B') w) (Cy q))) = x3
      lib_ring)
  have P1 := pl B B1 uB uB1 n1 (fun l => (Yc m l w).v) (fun z hz μ hμ => (a' z hz μ hμ).1)
  have P2 := pl B' B1' uB' uB1' n2 (fun l => (Yd m l w).v) (fun z hz μ hμ => (a' z hz μ hμ).2)
  -- the time links
  have T : ratO.le (ratR.mul s (sm ratR (fun l => nr ratR (Tl q m w B1' l)) (Lb (cu (q + 1)) m))) (ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (sm ratR (fun l => nr ratR (Tl q m w B' l)) (Lb (cu (q + 1)) m)))
        (ratR.mul (cN ratR (Lb (cu (q + 1)) m).length) (ratR.mul (ratR.add ratR.one s) (ratR.mul (cN ratR 36) (ratR.mul ε (ratR.mul (Q0 (Fc q m B B') w) (Cz q))))))) :=
    TimeQuad.sums ratR ratO (fun l => nr ratR (Tl q m w B1' l)) (fun l => nr ratR (Tl q m w B' l)) _ _ _ _ (fun l hl => by
      have c : ratO.le (nr ratR (Kc m (tL (cu (q + 1)) m l) w).v) (ratR.mul (Q0 (Fc q m B B') w) (Cz q)) := by
        obtain ⟨z, hz, h1⟩ := mem_fm _ _ _ hl
        obtain ⟨μ, hμ, h2⟩ := mem_fm _ _ _ h1
        cases h2 with
        | tail _ h => exact nomatch h
        | head =>
          rw [tL_nu (cu (q + 1)) m hV z (sts3_in _ z hz) μ (rg_lt _ _ hμ)]
          exact b' _ (up3_in _ z (sts3_in _ z hz) μ)
      have d := tf_d (B' l) (B1' l) (uB' l) (uB1' l) (Yc m l w).v (Yd m l w).v (Kc m (sL (cu (q + 1)) m l) w).v (Kc m (tL (cu (q + 1)) m l) w).v ε _ (n2.1 l) c
      have k := ratO.mul_nonneg _ _ o1 (to_sub ratR ratO _ _ d)
      refine ratO.le_trans _ _ _ (crs s (Tl q m w B' l) (Tl q m w B1' l)) (of_cert ratR ratO _ _ _ k ?_)
      show _ = ratR.mul (ratR.add ratR.one s) (ratR.add _ (ratR.neg (nr ratR (df3 ratR (Tl q m w B1' l) (Tl q m w B' l)))))
      generalize nr ratR (Tl q m w B' l) = x1
      generalize nr ratR (df3 ratR (Tl q m w B1' l) (Tl q m w B' l)) = x2
      generalize ratR.mul (cN ratR 36) (ratR.mul ε (ratR.mul (Q0 (Fc q m B B') w) (Cz q))) = x3
      lib_ring)
  have R := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ T) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ P1) (to_sub ratR ratO _ _ P2))
  have e0 := ex q m w B B' uB uB'
  rw [ex q m w B1 B1' uB1 uB1']
  refine of_cert ratR ratO _ _ _ R ?_
  generalize Q0 (Fc q m B B') w = y at e0 ⊢
  unfold Qe at e0 ⊢
  unfold Ec
  generalize sm ratR (fun l => nr ratR (Tl q m w B' l)) (Lb (cu (q + 1)) m) = x1 at e0 ⊢
  generalize sm ratR (fun p => nr ratR (fp B (fun l => (Yc m l w).v) p)) (Pb (cu (q + 1)) m) = x2 at e0 ⊢
  generalize sm ratR (fun p => nr ratR (fp B' (fun l => (Yd m l w).v) p)) (Pb (cu (q + 1)) m) = x3 at e0 ⊢
  generalize sm ratR (fun l => nr ratR (Tl q m w B1' l)) (Lb (cu (q + 1)) m) = x4
  generalize sm ratR (fun p => nr ratR (fp B1 (fun l => (Yc m l w).v) p)) (Pb (cu (q + 1)) m) = x5
  generalize sm ratR (fun p => nr ratR (fp B1' (fun l => (Yd m l w).v) p)) (Pb (cu (q + 1)) m) = x6
  generalize cN ratR 36 = c
  generalize cN ratR (Lb (cu (q + 1)) m).length = n1
  generalize cN ratR (Pb (cu (q + 1)) m).length = n2
  generalize Cy q = c1
  generalize Cz q = c2
  have e1 : ratR.mul (ratR.add (ratR.add s (ratR.mul s s)) (ratR.mul (ratR.add ratR.one s) (ratR.mul ε (ratR.add (ratR.mul n1 (ratR.mul c c2)) (ratR.add (ratR.mul n2 (ratR.mul c c1)) (ratR.mul n2 (ratR.mul c c1))))))) y =
      ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (ratR.add x1 (ratR.add x2 x3))) (ratR.mul (ratR.mul (ratR.add ratR.one s) (ratR.mul ε (ratR.add (ratR.mul n1 (ratR.mul c c2)) (ratR.add (ratR.mul n2 (ratR.mul c c1)) (ratR.mul n2 (ratR.mul c c1)))))) y) := by
    rw [← e0]
    lib_ring
  rw [e1]
  lib_ring
end

end FormNear
#print axioms FormNear.cjw
#print axioms FormNear.m1w
#print axioms FormNear.q_v
#print axioms FormNear.fo_w
#print axioms FormNear.fo_ex
#print axioms FormNear.gt_w
#print axioms FormNear.gt_ex
#print axioms FormNear.fld_w
#print axioms FormNear.ex
#print axioms FormNear.two
#print axioms FormNear.prod_d
#print axioms FormNear.dq_qc
#print axioms FormNear.rot_d
#print axioms FormNear.crs
#print axioms FormNear.form_d
#print axioms FormNear.tf_d
#print axioms FormNear.sides
#print axioms FormNear.near
#print axioms FormNear.exl
#print axioms FormNear.exg
