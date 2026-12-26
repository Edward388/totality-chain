/-
  ym/ObsShape — T45, CL3, local observables, step 8: the limit of the means of products of plaquettes does not depend on the shape of the box.
    IsS c t    a side 2^(c+i+4)
    side_o     one side is doubled if it has doublings left
    round_o    every side with doublings left is doubled once
    shape_o    from a box whose losses are at most 1 + s, s ≤ 1/1000, to the box with the sides doubled n0, n1, n2, n3 times: the means
               of every product of plaquettes in the cube of side 2^c differ by at most 42 s
    obs_shape  **after a closed box: the means in two boxes whose sides are c' times powers of two, c' the side after j + 3 doublings,
               differ by at most 84 ep (j + 3), whatever the shapes, for every product of plaquettes in the cube of side 2^c**
  No constant depends on the volume, on the shape or on the number of plaquettes.  That some box closes is a hypothesis.
  The comparisons are those of the limits of the truncation.  Lean 4 core only, no axioms.
-/
import ym.ObsCube
import ym.ShapeLim

namespace ObsShape

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxIter
open TwistBox (St)
open YMChain (Pos)
open BoxDbl (b2 b2_nn)
open ClosedStep (bb cm sd F0 cm_mono pf_nb sd_big)
open SideLim (dd)
open ClosedCyc (l le_dec Start)
open ExpLoss (Lz o1 lnn ep ep_nn ep_le exp_loss)
open WedgeConv (Mj)
open MeanStep (me_rf)
open MeanLim (dn_mj)
open ShapeLim (IsM isM_up Qs qs_a qs_b Nm up dn_up pd pd_ne num le0 ep_sm le_sum4 sh me_sy)
open ObsCube (MO mo_tr mo_mono moA moB so3 mj_le dd_le)

/-- a side of the form 2^(c+i+4) -/
def IsS (c t : Nat) : Prop := ∃ i, t = Mj (c + (i + 2))

theorem isS_M (c t : Nat) (h : IsS c t) : IsM t := by
  obtain ⟨i, e⟩ := h
  exact ⟨c + i, e⟩

theorem isS_dd (c t : Nat) (h : IsS c t) : IsS c (dd t) := by
  obtain ⟨i, e⟩ := h
  exact ⟨i + 1, by
    rw [e]
    rfl⟩

theorem isS_up (c t : Nat) (h : IsS c t) : ∀ n, IsS c (up t n)
  | 0 => h
  | _ + 1 => isS_dd c t h

theorem isS_le (c t : Nat) (h : IsS c t) : Mj c ≤ t := by
  obtain ⟨i, e⟩ := h
  rw [e]
  exact mj_le c (i + 2)

section
variable (g : Q) (hg : ratO.le ratR.zero g) (c : Nat) (s : Q) (hs : ratO.le ratR.zero s) (hT : ratO.le s (l 10))
include hg hs hT

/-- **one side** -/
theorem side_o (a b d t : Nat) (ht : IsS c t) (ha : Mj c ≤ a) (hb : Mj c ≤ b) (hd : Mj c ≤ d) (F0' F1 F2 : Prop) (n A c0 c1 c2 : Nat)
    (N : ClosedCyc.le (.mul (.l A) (.l 10)) (.l 5000) = true) (h : Qs g s a b d t F0' F1 F2 (n ≠ 0) c0 c1 c2 A) :
    MO g (Mj c) (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (up t n)) (ratR.add (ratR.mul (l A) s) (ratR.mul (l A) s)) := by
  obtain ⟨x0, x1, x2, x3, ⟨p0, p1, p2, p3⟩, L, h0, h1, h2, h3⟩ := h
  have As := ratO.mul_nonneg _ _ (lnn A) hs
  cases n with
  | zero => exact mo_mono g hg (Mj c) _ _ _ _ _ _ _ _ ratR.zero _ (add_nn _ _ As As) (fun _ _ => me_rf _ _)
  | succ n =>
    have hx3 := h3 (fun e => Nat.noConfusion e)
    have B := pf_nb (bb (a, b, d, t)) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ F0 (b2 g) (b2_nn g hg)
    have L' : Lz g (a, b, d, t) x0 x1 x2 (ratR.mul (l A) s) :=
      ⟨L.l0, L.l1, L.l2, le_tran _ _ _ L.l3 (cm_mono _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) hx3) _ B)⟩
    obtain ⟨i, ei⟩ := ht
    have sm : ratO.le (ratR.mul (l A) s) (l 5000) := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn A) hT) (le_dec (.mul (.l A) (.l 10)) (.l 5000) N)
    exact so3 g hg c i t ei a b d x0 x1 x2 _ L' As sm ha hb hd

/-- **every side once** -/
theorem round_o (a b d t : Nat) (ha : IsS c a) (hb : IsS c b) (hd : IsS c d) (ht : IsS c t) (n0 n1 n2 n3 : Nat)
    (h : Qs g s a b d t (n0 ≠ 0) (n1 ≠ 0) (n2 ≠ 0) (n3 ≠ 0) 10000 10000 10000 10000) :
    MO g (Mj c) (sd a, sd b, sd d, sd t) (sd (up a n0), sd (up b n1), sd (up d n2), sd (up t n3)) (ratR.mul (l 374000) s) := by
  have la := isS_le c a ha
  have lb := isS_le c b hb
  have ld := isS_le c d hd
  have lt := isS_le c t ht
  have ua := isS_le c _ (isS_up c a ha n0)
  have ub := isS_le c _ (isS_up c b hb n1)
  have ud := isS_le c _ (isS_up c d hd n2)
  have ut := isS_le c _ (isS_up c t ht n3)
  have q1 := (ShapeLim.side g hg s hs hT a b d t (isS_M c t ht) _ _ _ n3 10000 5010 6 10000 10000 10000 22000 22000 22000 (by constructor <;> decide +kernel) h).1
  have m1 := side_o g hg c s hs hT a b d t ht la lb ld _ _ _ n3 10000 _ _ _ (by decide +kernel) h
  have q2 := (ShapeLim.side g hg s hs hT b a (up t n3) d (isS_M c d hd) _ _ _ n2 22000 24300 25 22000 22000 6 48400 48400 38 (by constructor <;> decide +kernel) (qs_a q1)).1
  have m2 := side_o g hg c s hs hT b a (up t n3) d hd lb la ut _ _ _ n2 22000 _ _ _ (by decide +kernel) (qs_a q1)
  have q3 := (ShapeLim.side g hg s hs hT (up t n3) (up d n2) b a (isS_M c a ha) _ _ _ n0 48400 117500 118 38 25 48400 196 196 106480 (by constructor <;> decide +kernel) (qs_b q2)).1
  have m3 := side_o g hg c s hs hT (up t n3) (up d n2) b a ha ut ud lb _ _ _ n0 48400 _ _ _ (by decide +kernel) (qs_b q2)
  have m4 := side_o g hg c s hs hT (up d n2) (up t n3) (up a n0) b hb ud ut ua _ _ _ n1 106480 _ _ _ (by decide +kernel) (qs_a q3)
  have r2 := moA g _ (Mj c) a b d (up t n3) a b (up d n2) (up t n3) m2
  have r3 := moA g _ (Mj c) a b (up d n2) (up t n3) (up a n0) b (up d n2) (up t n3) (moB g _ (Mj c) b a (up t n3) (up d n2) b (up a n0) (up t n3) (up d n2) m3)
  have r4 := moB g _ (Mj c) (up a n0) b (up d n2) (up t n3) (up a n0) (up b n1) (up d n2) (up t n3) m4
  refine mo_mono g hg (Mj c) _ _ _ _ _ _ _ _ _ _ ?_ (mo_tr g hg (Mj c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mo_tr g hg (Mj c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 r2) (mo_tr g hg (Mj c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3 r4))
  have k := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.add (.add (.add (.l 10000) (.l 10000)) (.add (.l 22000) (.l 22000))) (.add (.add (.l 48400) (.l 48400)) (.add (.l 106480) (.l 106480))))
    (.l 374000) (by decide +kernel))) hs
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ k (R2aAbs.leq ratR ratO _ _ ?_)
  change ratR.mul (ratR.add (l 374000) (ratR.neg (ratR.add (ratR.add (ratR.add (l 10000) (l 10000)) (ratR.add (l 22000) (l 22000))) (ratR.add (ratR.add (l 48400) (l 48400)) (ratR.add (l 106480) (l 106480)))))) s = _
  generalize l 374000 = v
  generalize l 10000 = u1
  generalize l 22000 = u2
  generalize l 48400 = u3
  generalize l 106480 = u4
  lib_ring

end

theorem dn_le (c : Nat) : ∀ n t, Mj c ≤ t → Mj c ≤ ClosedCyc.dn t n
  | 0, _, h => h
  | n + 1, t, h => dd_le _ _ (dn_le c n t h)

/-- **all shapes** -/
theorem shape_o (g : Q) (hg : ratO.le ratR.zero g) (c : Nat) : ∀ (N : Nat) (s : Q), ratO.le ratR.zero s → ratO.le s (l 10) → ∀ a b d t, IsS c a → IsS c b → IsS c d → IsS c t →
    ∀ n0 n1 n2 n3, n0 ≤ N → n1 ≤ N → n2 ≤ N → n3 ≤ N → Qs g s a b d t (n0 ≠ 0) (n1 ≠ 0) (n2 ≠ 0) (n3 ≠ 0) 10000 10000 10000 10000 →
    MO g (Mj c) (sd a, sd b, sd d, sd t) (sd (ClosedCyc.dn a n0), sd (ClosedCyc.dn b n1), sd (ClosedCyc.dn d n2), sd (ClosedCyc.dn t n3)) (ratR.mul (l 420000) s)
  | 0, s, hs, _, a, b, d, t, _, _, _, _, n0, n1, n2, n3, e0, e1, e2, e3, _ => by
    rw [le0 _ e0, le0 _ e1, le0 _ e2, le0 _ e3]
    exact mo_mono g hg (Mj c) _ _ _ _ _ _ _ _ ratR.zero _ (ratO.mul_nonneg _ _ (lnn _) hs) (fun _ _ => me_rf _ _)
  | N + 1, s, hs, hT, a, b, d, t, ha, hb, hd, ht, n0, n1, n2, n3, e0, e1, e2, e3, h => by
    have q := (ShapeLim.round g hg s hs hT a b d t (isS_M c a ha) (isS_M c b hb) (isS_M c d hd) (isS_M c t ht) n0 n1 n2 n3 h).1
    have m := round_o g hg c s hs hT a b d t ha hb hd ht n0 n1 n2 n3 h
    have s0 := ratO.mul_nonneg _ _ (lnn 1000) hs
    have s1 : ratO.le (ratR.mul (l 1000) s) (l 10) := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) hT) (le_dec (.mul (.l 1000) (.l 10)) (.l 10) (by decide +kernel))
    have w : ∀ x : Q, ratO.le x (ratR.mul (l 1000) s) → ratO.le x (ratR.mul (l 10000) (ratR.mul (l 1000) s)) := fun x hx =>
      ratO.le_trans _ _ _ hx (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (GramCorr.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) s0))
    have q' : Qs g (ratR.mul (l 1000) s) (up a n0) (up b n1) (up d n2) (up t n3) (Nat.pred n0 ≠ 0) (Nat.pred n1 ≠ 0) (Nat.pred n2 ≠ 0) (Nat.pred n3 ≠ 0) 10000 10000 10000 10000 := by
      obtain ⟨x0, x1, x2, x3, p, L, h0, h1, h2, h3⟩ := q
      exact ⟨x0, x1, x2, x3, p, L, fun f => w _ (h0 (pd_ne _ f)), fun f => w _ (h1 (pd_ne _ f)), fun f => w _ (h2 (pd_ne _ f)), fun f => w _ (h3 (pd_ne _ f))⟩
    have ua := isS_up c a ha n0
    have ub := isS_up c b hb n1
    have ud := isS_up c d hd n2
    have ut := isS_up c t ht n3
    have r := shape_o g hg c N _ s0 s1 _ _ _ _ ua ub ud ut _ _ _ _ (pd N _ e0) (pd N _ e1) (pd N _ e2) (pd N _ e3) q'
    rw [dn_up, dn_up, dn_up, dn_up] at r
    exact mo_mono g hg (Mj c) _ _ _ _ _ _ _ _ _ _ (num s hs) (mo_tr g hg (Mj c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ m r (isS_le c a ha) (isS_le c b hb) (isS_le c d hd) (isS_le c t ht)
      (isS_le c _ ua) (isS_le c _ ub) (isS_le c _ ud) (isS_le c _ ut) (dn_le c _ _ (isS_le c a ha)) (dn_le c _ _ (isS_le c b hb)) (dn_le c _ _ (isS_le c d hd)) (dn_le c _ _ (isS_le c t ht)))

/-! ## after a closed box -/

section
variable (g : Q) (hg : ratO.le ratR.zero g) (c n r : Nat) (hr : r = Mj n) (h : Start g (r, r, r, r)) (j i : Nat) (hj : n + (j + 3) = c + (i + 2))
include hg hr h hj

/-- **from the cube to any shape** -/
theorem obs_cube (n0 n1 n2 n3 : Nat) :
    MO g (Mj c) (sh (ClosedCyc.dn r (j + 3)) 0 0 0 0) (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) (ratR.mul (l 420000) (ep (j + 3))) := by
  have k : IsS c (ClosedCyc.dn r (j + 3)) := ⟨i, by rw [hr, dn_mj, hj]⟩
  have L := exp_loss g hg r h (j + 3)
  have e0 := ep_nn (j + 3)
  have w : ratO.le (ep (j + 3)) (ratR.mul (l 10000) (ep (j + 3))) :=
    ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (GramCorr.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) e0)
  obtain ⟨u0, u1, u2, u3⟩ := le_sum4 n0 n1 n2 n3
  exact shape_o g hg c (n0 + n1 + n2 + n3) _ e0 (ep_sm j) _ _ _ _ k k k k n0 n1 n2 n3 u0 u1 u2 u3 ⟨_, _, _, _, ⟨e0, e0, e0, e0⟩, L, fun _ => w, fun _ => w, fun _ => w, fun _ => w⟩

/-- **two boxes of any shapes** -/
theorem obs_shape (n0 n1 n2 n3 k0 k1 k2 k3 : Nat) :
    MO g (Mj c) (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) (sh (ClosedCyc.dn r (j + 3)) k0 k1 k2 k3) (ratR.add (ratR.mul (l 420000) (ep (j + 3))) (ratR.mul (l 420000) (ep (j + 3)))) := by
  have u : Mj c ≤ ClosedCyc.dn r (j + 3) := by
    rw [hr, dn_mj, hj]
    exact mj_le c (i + 2)
  have v : ∀ n, Mj c ≤ ClosedCyc.dn (ClosedCyc.dn r (j + 3)) n := fun n => dn_le c n _ u
  exact mo_tr g hg (Mj c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun w hw => me_sy (obs_cube g hg c n r hr h j i hj n0 n1 n2 n3 w hw)) (obs_cube g hg c n r hr h j i hj k0 k1 k2 k3)
    (v _) (v _) (v _) (v _) (v _) (v _) (v _) (v _) (v _) (v _) (v _) (v _)

end

end ObsShape

#print axioms ObsShape.side_o
#print axioms ObsShape.round_o
#print axioms ObsShape.shape_o
#print axioms ObsShape.obs_cube
#print axioms ObsShape.obs_shape
