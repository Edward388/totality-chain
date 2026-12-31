/-
  ym/TwColor — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 15): the form of a slice for a background in one
  maximal torus of SU(2), divided by the colours.
  To g says that the vector part of g has only the third component; such unit quaternions are the rotations about the third axis.
    rot_x, rot_y, rot_z   g a g* turns (a_x, a_y) by twice the angle of g and leaves a_z
    fm_s, tf_s            the curl and the time part keep the plane (x, y) and the axis z apart
    split                 **Qg(y, y', k) = Qg of the plane parts + Qg of the axis parts**, for every background in the torus
    axis                  **the axis part is the form for the background 1**
  Qg is the sum of squares of ym/FormNear (ex) for any fields, any links and any plaquettes.  So one colour has no phase and the other two are
  one complex field with twice the angle.  The background need not be flat.  Backgrounds which do not commute are not treated here, and the
  determinants are not taken.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FormNear

namespace TwColor

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr ad ng)
open SheetSum (qo)
open CurlMove (plq)
open GaussSum (sm)
open AdGap (rot df3)
open TreeCurl (form)
open KTree (tf)
open FormNear (fp)

theorem v3e : ∀ a b : V3 Q, a.x = b.x → a.y = b.y → a.z = b.z → a = b
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

/-- in the torus of the third axis -/
def To (g : H4 Q) : Prop := g.v.x = ratR.zero ∧ g.v.y = ratR.zero

theorem to_qc (g : H4 Q) (h : To g) : To (qc ratR g) := by
  cases g with | mk w v =>
  cases v with | mk x y z =>
  obtain ⟨hx, hy⟩ := h
  have ex : x = ratR.zero := hx
  have ey : y = ratR.zero := hy
  rw [ex, ey]
  constructor
  · show ratR.neg ratR.zero = ratR.zero
    lib_ring
  · show ratR.neg ratR.zero = ratR.zero
    lib_ring

theorem to_qm (g h : H4 Q) (a : To g) (b : To h) : To (qm ratR g h) := by
  cases g with | mk w v =>
  cases v with | mk x y z =>
  cases h with | mk w' v' =>
  cases v' with | mk x' y' z' =>
  obtain ⟨hx, hy⟩ := a
  obtain ⟨hx', hy'⟩ := b
  have ex : x = ratR.zero := hx
  have ey : y = ratR.zero := hy
  have ex' : x' = ratR.zero := hx'
  have ey' : y' = ratR.zero := hy'
  rw [ex, ey, ex', ey']
  constructor
  · dsimp only [TwistGap.qm, TwistGap.cr, TwistGap.ad, TwistGap.sc]
    lib_ring
  · dsimp only [TwistGap.qm, TwistGap.cr, TwistGap.ad, TwistGap.sc]
    lib_ring

/-- the number 2 -/
def two : Q := ratR.add ratR.one ratR.one

section
variable (g : H4 Q) (h : To g) (a : V3 Q)

include h in
theorem rot_x : (rot ratR g a).x = ratR.add (ratR.mul (ratR.add (ratR.mul g.w g.w) (ratR.neg (ratR.mul g.v.z g.v.z))) a.x) (ratR.neg (ratR.mul (ratR.mul two (ratR.mul g.w g.v.z)) a.y)) := by
  cases g with | mk w v =>
  cases v with | mk x y z =>
  cases a with | mk a b c =>
  obtain ⟨hx, hy⟩ := h
  have ex : x = ratR.zero := hx
  have ey : y = ratR.zero := hy
  rw [ex, ey]
  dsimp only [two, AdGap.rot, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
  lib_ring

include h in
theorem rot_y : (rot ratR g a).y = ratR.add (ratR.mul (ratR.mul two (ratR.mul g.w g.v.z)) a.x) (ratR.mul (ratR.add (ratR.mul g.w g.w) (ratR.neg (ratR.mul g.v.z g.v.z))) a.y) := by
  cases g with | mk w v =>
  cases v with | mk x y z =>
  cases a with | mk a b c =>
  obtain ⟨hx, hy⟩ := h
  have ex : x = ratR.zero := hx
  have ey : y = ratR.zero := hy
  rw [ex, ey]
  dsimp only [two, AdGap.rot, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
  lib_ring

include h in
theorem rot_z : (rot ratR g a).z = ratR.mul (qn ratR g) a.z := by
  cases g with | mk w v =>
  cases v with | mk x y z =>
  cases a with | mk a b c =>
  obtain ⟨hx, hy⟩ := h
  have ex : x = ratR.zero := hx
  have ey : y = ratR.zero := hy
  rw [ex, ey]
  dsimp only [AdGap.rot, RectStokes.cj, TwistGap.qn, TwistGap.nr, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
  lib_ring
end

/-- the part in the plane -/
def pp (a : V3 Q) : V3 Q := ⟨a.x, a.y, ratR.zero⟩
/-- the part along the axis -/
def pz (a : V3 Q) : V3 Q := ⟨ratR.zero, ratR.zero, a.z⟩

theorem nr_s (a : V3 Q) : nr ratR a = ratR.add (nr ratR (pp a)) (nr ratR (pz a)) := by
  cases a with | mk a b c =>
  dsimp only [pp, pz, TwistGap.nr, TwistGap.dot]
  lib_ring

theorem pp_ad (a b : V3 Q) : pp (ad ratR a b) = ad ratR (pp a) (pp b) :=
  v3e _ _ rfl rfl (by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring)

theorem pp_df (a b : V3 Q) : pp (df3 ratR a b) = df3 ratR (pp a) (pp b) :=
  v3e _ _ rfl rfl (by
    show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero)
    lib_ring)

theorem z0a : ratR.zero = ratR.add ratR.zero ratR.zero := by lib_ring
theorem z0d : ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero) := by lib_ring

theorem pz_ad (a b : V3 Q) : pz (ad ratR a b) = ad ratR (pz a) (pz b) := v3e _ _ z0a z0a rfl
theorem pz_df (a b : V3 Q) : pz (df3 ratR a b) = df3 ratR (pz a) (pz b) := v3e _ _ z0d z0d rfl

theorem pp_rot (g : H4 Q) (h : To g) (a : V3 Q) : pp (rot ratR g a) = rot ratR g (pp a) :=
  v3e _ _ ((rot_x g h a).trans (rot_x g h (pp a)).symm) ((rot_y g h a).trans (rot_y g h (pp a)).symm) (by
    rw [rot_z g h]
    show ratR.zero = ratR.mul _ ratR.zero
    generalize qn ratR g = x
    lib_ring)

theorem pz_rot (g : H4 Q) (h : To g) (a : V3 Q) : pz (rot ratR g a) = rot ratR g (pz a) := by
  refine v3e _ _ ?_ ?_ ((rot_z g h a).trans (rot_z g h (pz a)).symm)
  · rw [rot_x g h]
    show ratR.zero = ratR.add (ratR.mul _ ratR.zero) (ratR.neg (ratR.mul _ ratR.zero))
    generalize ratR.add (ratR.mul g.w g.w) (ratR.neg (ratR.mul g.v.z g.v.z)) = x
    generalize ratR.mul two (ratR.mul g.w g.v.z) = y
    lib_ring
  · rw [rot_y g h]
    show ratR.zero = ratR.add (ratR.mul _ ratR.zero) (ratR.mul _ ratR.zero)
    generalize ratR.add (ratR.mul g.w g.w) (ratR.neg (ratR.mul g.v.z g.v.z)) = x
    generalize ratR.mul two (ratR.mul g.w g.v.z) = y
    lib_ring

theorem to_1 : To (qo ratR) := ⟨rfl, rfl⟩

/-- a unit of the torus does not turn the axis -/
theorem rot_ax (g : H4 Q) (h : To g) (u : qn ratR g = ratR.one) (a : V3 Q) : rot ratR g (pz a) = pz a := by
  rw [← pz_rot g h a]
  refine v3e _ _ rfl rfl ?_
  show (rot ratR g a).z = a.z
  rw [rot_z g h, u, ratR.one_mul]

/-! ## the terms of the form -/

section
variable (x1 W P : H4 Q) (h1 : To x1) (h2 : To W) (h3 : To P) (a b c d : V3 Q)

include h1 h2 h3 in
theorem fm_s : pp (form x1 W P a b c d) = form x1 W P (pp a) (pp b) (pp c) (pp d) ∧ pz (form x1 W P a b c d) = form x1 W P (pz a) (pz b) (pz c) (pz d) := by
  unfold form
  constructor
  · rw [pp_df, pp_ad, pp_ad, pp_rot _ h1, pp_rot _ h2, pp_rot _ h3]
  · rw [pz_df, pz_ad, pz_ad, pz_rot _ h1, pz_rot _ h2, pz_rot _ h3]

include h1 in
theorem tf_s : pp (tf x1 a b c d) = tf x1 (pp a) (pp b) (pp c) (pp d) ∧ pz (tf x1 a b c d) = tf x1 (pz a) (pz b) (pz c) (pz d) := by
  unfold tf
  constructor
  · rw [pp_ad, pp_df, pp_df, pp_rot _ h1]
  · rw [pz_ad, pz_df, pz_df, pz_rot _ h1]
end

/-! ## the form -/

section
variable (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))

/-- the sum of squares of ym/FormNear for any fields -/
def Qg (B B' : Nat → H4 Q) (y y' k : Nat → V3 Q) : Q :=
  ratR.add (sm ratR (fun l => nr ratR (tf (B' l) (y l) (y' l) (k (s l)) (k (t l)))) L)
    (ratR.add (sm ratR (fun p => nr ratR (fp B y p)) P) (sm ratR (fun p => nr ratR (fp B' y' p)) P))

variable (B B' : Nat → H4 Q) (h : ∀ l, To (B l)) (h' : ∀ l, To (B' l)) (y y' k : Nat → V3 Q)

theorem to_w (B : Nat → H4 Q) (h : ∀ l, To (B l)) (p : Nat × Nat × Nat × Nat) : To (qm ratR (qm ratR (B p.1) (B p.2.1)) (qc ratR (B p.2.2.1))) :=
  to_qm _ _ (to_qm _ _ (h _) (h _)) (to_qc _ (h _))

theorem to_p (B : Nat → H4 Q) (h : ∀ l, To (B l)) (p : Nat × Nat × Nat × Nat) : To (plq ratR B p) := to_qm _ _ (to_w B h p) (to_qc _ (h _))

theorem fp_s (B : Nat → H4 Q) (h : ∀ l, To (B l)) (y : Nat → V3 Q) (p : Nat × Nat × Nat × Nat) :
    nr ratR (fp B y p) = ratR.add (nr ratR (fp B (fun l => pp (y l)) p)) (nr ratR (fp B (fun l => pz (y l)) p)) := by
  have e := fm_s _ _ _ (h p.1) (to_w B h p) (to_p B h p) (y p.1) (y p.2.1) (y p.2.2.1) (y p.2.2.2)
  rw [nr_s]
  unfold FormNear.fp
  rw [e.1, e.2]

include h h' in
/-- **the plane and the axis** -/
theorem split : Qg s t L P B B' y y' k = ratR.add (Qg s t L P B B' (fun l => pp (y l)) (fun l => pp (y' l)) (fun i => pp (k i)))
    (Qg s t L P B B' (fun l => pz (y l)) (fun l => pz (y' l)) (fun i => pz (k i))) := by
  have a1 := CellLoss.sm_cg ratR (fun l => nr ratR (tf (B' l) (y l) (y' l) (k (s l)) (k (t l))))
    (fun l => ratR.add (nr ratR (tf (B' l) (pp (y l)) (pp (y' l)) (pp (k (s l))) (pp (k (t l))))) (nr ratR (tf (B' l) (pz (y l)) (pz (y' l)) (pz (k (s l))) (pz (k (t l)))))) (fun l => by
      have e := tf_s (B' l) (h' l) (y l) (y' l) (k (s l)) (k (t l))
      show nr ratR (tf (B' l) (y l) (y' l) (k (s l)) (k (t l))) = _
      rw [nr_s, e.1, e.2]) L
  have a2 := CellLoss.sm_cg ratR (fun p => nr ratR (fp B y p)) _ (fun p => fp_s B h y p) P
  have a3 := CellLoss.sm_cg ratR (fun p => nr ratR (fp B' y' p)) _ (fun p => fp_s B' h' y' p) P
  unfold Qg
  rw [a1, a2, a3, CellLoss.sm_ad, CellLoss.sm_ad, CellLoss.sm_ad]
  generalize sm ratR (fun l => nr ratR (tf (B' l) (pp (y l)) (pp (y' l)) (pp (k (s l))) (pp (k (t l))))) L = u1
  generalize sm ratR (fun l => nr ratR (tf (B' l) (pz (y l)) (pz (y' l)) (pz (k (s l))) (pz (k (t l))))) L = u2
  generalize sm ratR (fun p => nr ratR (fp B (fun l => pp (y l)) p)) P = u3
  generalize sm ratR (fun p => nr ratR (fp B (fun l => pz (y l)) p)) P = u4
  generalize sm ratR (fun p => nr ratR (fp B' (fun l => pp (y' l)) p)) P = u5
  generalize sm ratR (fun p => nr ratR (fp B' (fun l => pz (y' l)) p)) P = u6
  lib_ring

theorem un_w (B : Nat → H4 Q) (u : ∀ l, qn ratR (B l) = ratR.one) (p : Nat × Nat × Nat × Nat) : qn ratR (qm ratR (qm ratR (B p.1) (B p.2.1)) (qc ratR (B p.2.2.1))) = ratR.one :=
  RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (u _) (u _)) ((RectStokes.qn_qc ratR _).trans (u _))

theorem fp_1 (B : Nat → H4 Q) (h : ∀ l, To (B l)) (u : ∀ l, qn ratR (B l) = ratR.one) (y : Nat → V3 Q) (p : Nat × Nat × Nat × Nat) :
    fp B (fun l => pz (y l)) p = fp (fun _ => qo ratR) (fun l => pz (y l)) p := by
  have o1 : ∀ _ : Nat, To (qo ratR) := fun _ => to_1
  have ou : ∀ _ : Nat, qn ratR (qo ratR) = ratR.one := fun _ => by
    dsimp only [SheetSum.qo, TwistGap.qn, TwistGap.nr, TwistGap.dot]
    lib_ring
  unfold FormNear.fp TreeCurl.form
  rw [rot_ax _ (h p.1) (u p.1), rot_ax _ (to_w B h p) (un_w B u p), rot_ax _ (to_p B h p) (PlaqBack.plq_un ratR B u p),
    rot_ax _ (o1 p.1) (ou p.1), rot_ax _ (to_w (fun _ => qo ratR) o1 p) (un_w (fun _ => qo ratR) ou p), rot_ax _ (to_p (fun _ => qo ratR) o1 p) (PlaqBack.plq_un ratR (fun _ => qo ratR) ou p)]

include h h' in
/-- **the axis has no phase** -/
theorem axis (u : ∀ l, qn ratR (B l) = ratR.one) (u' : ∀ l, qn ratR (B' l) = ratR.one) :
    Qg s t L P B B' (fun l => pz (y l)) (fun l => pz (y' l)) (fun i => pz (k i)) =
    Qg s t L P (fun _ => qo ratR) (fun _ => qo ratR) (fun l => pz (y l)) (fun l => pz (y' l)) (fun i => pz (k i)) := by
  have ou : qn ratR (qo ratR) = ratR.one := by
    dsimp only [SheetSum.qo, TwistGap.qn, TwistGap.nr, TwistGap.dot]
    lib_ring
  have a1 := CellLoss.sm_cg ratR (fun l => nr ratR (tf (B' l) (pz (y l)) (pz (y' l)) (pz (k (s l))) (pz (k (t l)))))
    (fun l => nr ratR (tf (qo ratR) (pz (y l)) (pz (y' l)) (pz (k (s l))) (pz (k (t l))))) (fun l => by
      show nr ratR (tf (B' l) (pz (y l)) (pz (y' l)) (pz (k (s l))) (pz (k (t l)))) = _
      unfold KTree.tf
      rw [rot_ax _ (h' l) (u' l), rot_ax _ to_1 ou]) L
  have a2 := CellLoss.sm_cg ratR (fun p => nr ratR (fp B (fun l => pz (y l)) p)) (fun p => nr ratR (fp (fun _ => qo ratR) (fun l => pz (y l)) p))
    (fun p => congrArg (nr ratR) (fp_1 B h u y p)) P
  have a3 := CellLoss.sm_cg ratR (fun p => nr ratR (fp B' (fun l => pz (y' l)) p)) (fun p => nr ratR (fp (fun _ => qo ratR) (fun l => pz (y' l)) p))
    (fun p => congrArg (nr ratR) (fp_1 B' h' u' y' p)) P
  unfold Qg
  rw [a1, a2, a3]
end

end TwColor
#print axioms TwColor.v3e
#print axioms TwColor.to_qc
#print axioms TwColor.to_qm
#print axioms TwColor.rot_x
#print axioms TwColor.rot_y
#print axioms TwColor.rot_z
#print axioms TwColor.nr_s
#print axioms TwColor.pp_ad
#print axioms TwColor.pp_df
#print axioms TwColor.z0a
#print axioms TwColor.z0d
#print axioms TwColor.pz_ad
#print axioms TwColor.pz_df
#print axioms TwColor.pp_rot
#print axioms TwColor.pz_rot
#print axioms TwColor.to_1
#print axioms TwColor.rot_ax
#print axioms TwColor.fm_s
#print axioms TwColor.tf_s
#print axioms TwColor.to_w
#print axioms TwColor.to_p
#print axioms TwColor.fp_s
#print axioms TwColor.split
#print axioms TwColor.un_w
#print axioms TwColor.fp_1
#print axioms TwColor.axis
