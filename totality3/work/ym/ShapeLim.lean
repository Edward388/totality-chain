/-
  ym/ShapeLim — T45, CL3, the mean of a plaquette, step 3: the limit does not depend on the shape of the box.
    side       one side is doubled if it has doublings left; the losses of the sides with doublings left stay small, those of the other
               sides are not needed
    round      every side with doublings left is doubled once: the small losses fall by the factor 1/10
    shape      from a box whose losses are at most 1 + s, s ≤ 1/1000, to the box with the sides doubled n0, n1, n2, n3 times, for all
               n0, n1, n2, n3: the means of a plaquette of any plane differ by at most 42 s
    shape_lim  **after a closed box: let c be the side after j + 3 doublings; the mean in any box whose sides are c times powers of two
               differs from the mean in the cube of side c by at most 42 ep (j + 3), whatever the shape**
    shape_two  two such boxes differ by at most 84 ep (j + 3)
  No constant depends on the volume or on the shape.  That some box closes is a hypothesis; shape_small: for small β there is none.
  The comparisons are those of the limits of the truncation.  Lean 4 core only, no axioms.
-/
import ym.MeanLim

namespace ShapeLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxIter
open TwistBox (St)
open YMChain (Pos)
open BoxDbl (b2 b2_nn)
open ClosedStep (bb cm sd F0 cm_mono pf_nb sd_big)
open SideLim (dd)
open FluxSwap (PF wA wB)
open ClosedCyc (l le_dec Start)
open LossFall (Ls)
open ExpLoss (Lz o1 o1_nn lnn n1 n2 lstep ex_a ex_b ep ep_nn ep_le exp_loss)
open WedgeConv (Mj)
open MeanStep
open MeanLim

/-- a side of the form 2^(i+4) -/
def IsM (t : Nat) : Prop := ∃ i, t = Mj (i + 2)

theorem isM_dd (t : Nat) (h : IsM t) : IsM (dd t) := by
  obtain ⟨i, e⟩ := h
  exact ⟨i + 1, by
    rw [e]
    rfl⟩

/-- doubled once if there is a doubling left -/
def up (t : Nat) : Nat → Nat
  | 0 => t
  | _ + 1 => dd t

theorem dn_dd (t : Nat) : ∀ n, ClosedCyc.dn (dd t) n = dd (ClosedCyc.dn t n)
  | 0 => rfl
  | n + 1 => congrArg dd (dn_dd t n)

theorem dn_up (t : Nat) : ∀ n, ClosedCyc.dn (up t n) (Nat.pred n) = ClosedCyc.dn t n
  | 0 => rfl
  | n + 1 => dn_dd t n

theorem isM_up (t : Nat) (h : IsM t) : ∀ n, IsM (up t n)
  | 0 => h
  | _ + 1 => isM_dd t h

theorem pd (N : Nat) : ∀ n, n ≤ N + 1 → Nat.pred n ≤ N
  | 0, _ => Nat.zero_le N
  | _ + 1, h => Nat.le_of_succ_le_succ h

theorem pd_ne : ∀ n, Nat.pred n ≠ 0 → n ≠ 0
  | 0, h => fun _ => h rfl
  | _ + 1, _ => fun e => Nat.noConfusion e

/-! ## the state -/

/-- the losses; those of the sides with F are at most l k · s -/
def Qs (g s : Q) (a b d t : Nat) (F0' F1 F2 F3 : Prop) (k0 k1 k2 k3 : Nat) : Prop :=
  ∃ x0 x1 x2 x3, (ratO.le ratR.zero x0 ∧ ratO.le ratR.zero x1 ∧ ratO.le ratR.zero x2 ∧ ratO.le ratR.zero x3) ∧ Lz g (a, b, d, t) x0 x1 x2 x3 ∧
    (F0' → ratO.le x0 (ratR.mul (l k0) s)) ∧ (F1 → ratO.le x1 (ratR.mul (l k1) s)) ∧ (F2 → ratO.le x2 (ratR.mul (l k2) s)) ∧ (F3 → ratO.le x3 (ratR.mul (l k3) s))

theorem qs_a {g s : Q} {a b d t : Nat} {F0' F1 F2 F3 : Prop} {k0 k1 k2 k3 : Nat} (h : Qs g s a b d t F0' F1 F2 F3 k0 k1 k2 k3) : Qs g s b a t d F1 F0' F3 F2 k1 k0 k3 k2 := by
  obtain ⟨x0, x1, x2, x3, ⟨p0, p1, p2, p3⟩, L, h0, h1, h2, h3⟩ := h
  exact ⟨x1, x0, x3, x2, ⟨p1, p0, p3, p2⟩, ex_a g _ _ _ _ _ L, h1, h0, h3, h2⟩

theorem qs_b {g s : Q} {a b d t : Nat} {F0' F1 F2 F3 : Prop} {k0 k1 k2 k3 : Nat} (h : Qs g s a b d t F0' F1 F2 F3 k0 k1 k2 k3) : Qs g s d t a b F2 F3 F0' F1 k2 k3 k0 k1 := by
  obtain ⟨x0, x1, x2, x3, ⟨p0, p1, p2, p3⟩, L, h0, h1, h2, h3⟩ := h
  exact ⟨x2, x3, x0, x1, ⟨p2, p3, p0, p1⟩, ex_b g _ _ _ _ _ L, h2, h3, h0, h1⟩

/-- 1 + x' = (1 + x)² (1 + y) -/
def fx (x y : Q) : Q := ratR.add (ratR.mul (ratR.mul (o1 x) (o1 x)) (o1 y)) (ratR.neg ratR.one)

theorem fx_eq (x y : Q) : o1 (fx x y) = ratR.mul (ratR.mul (o1 x) (o1 x)) (o1 y) := by
  unfold fx
  generalize ratR.mul (ratR.mul (o1 x) (o1 x)) (o1 y) = z
  show ratR.add ratR.one (ratR.add z (ratR.neg ratR.one)) = z
  lib_ring

theorem fx_nn (x y : Q) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) : ratO.le ratR.zero (fx x y) := by
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (o1_nn x hx) (o1_nn x hx)) hy
  have b := ratO.mul_nonneg _ _ hx hx
  refine ratO.le_trans _ _ _ (add_nn _ _ a (add_nn _ _ (add_nn _ _ hx hx) b)) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold fx o1
  lib_ring

/-- the bound of the new loss -/
theorem fx_le (s x y : Q) (c η γ : Nat) (hs : ratO.le ratR.zero s) (hT : ratO.le s (l 10)) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) (h : ratO.le x (ratR.mul (l c) s))
    (k : ratO.le y (ratR.mul (l η) s))
    (hc : ratO.le (ratR.add (ratR.add (ratR.add (l c) (l c)) (ratR.mul (ratR.mul (l c) (l c)) (l 10))) (ratR.mul (l η) (ratR.mul (o1 (ratR.mul (l c) (l 10))) (o1 (ratR.mul (l c) (l 10)))))) (l γ)) :
    ratO.le (fx x y) (ratR.mul (l γ) s) := by
  have a := n2 (l c) (l η) (l γ) (l 10) s y (lnn _) (lnn _) hs hT k hc
  have b := OpPow.pw_le (o1 x) (o1 (ratR.mul (l c) s)) (o1_nn x hx) (ratO.add_le_add _ _ _ _ (ratO.le_refl _) h) 1
  change ratO.le (ratR.mul (o1 x) (o1 x)) (ratR.mul (o1 (ratR.mul (l c) s)) (o1 (ratR.mul (l c) s))) at b
  have q := ratO.le_trans _ _ _ (GramCorr.mr _ _ _ b (o1_nn y hy)) a
  rw [← fx_eq] at q
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ q) ?_
  unfold o1
  generalize ratR.mul (l γ) s = u
  generalize fx x y = v
  lib_ring

section
variable (g : Q) (hg : ratO.le ratR.zero g) (s : Q) (hs : ratO.le ratR.zero s) (hT : ratO.le s (l 10))
include hg hs hT

/-- the numbers of one step: A the loss of the doubled side, D the constant of its square, η the new loss, (c, c') the other sides -/
structure Nm (A D η c0 c1 c2 c0' c1' c2' : Nat) : Prop where
  half : ClosedCyc.le (.mul (.l A) (.l 10)) (.l 5000) = true
  one : ClosedCyc.le (.add (.mul (.l A) (.l A)) (.mul (.mul (.l D) (.mul (.l A) (.l A))) (.l 1))) (.add (.l D) (.l D)) = true
  lin : ClosedCyc.le (.mul (.l D) (.l 10)) (.l η) = true
  k0 : ClosedCyc.le (.add (.add (.add (.l c0) (.l c0)) (.mul (.mul (.l c0) (.l c0)) (.l 10))) (.mul (.l η) (.mul (.add .o (.mul (.l c0) (.l 10))) (.add .o (.mul (.l c0) (.l 10)))))) (.l c0') = true
  k1 : ClosedCyc.le (.add (.add (.add (.l c1) (.l c1)) (.mul (.mul (.l c1) (.l c1)) (.l 10))) (.mul (.l η) (.mul (.add .o (.mul (.l c1) (.l 10))) (.add .o (.mul (.l c1) (.l 10)))))) (.l c1') = true
  k2 : ClosedCyc.le (.add (.add (.add (.l c2) (.l c2)) (.mul (.mul (.l c2) (.l c2)) (.l 10))) (.mul (.l η) (.mul (.add .o (.mul (.l c2) (.l 10))) (.add .o (.mul (.l c2) (.l 10)))))) (.l c2') = true
  m0 : ClosedCyc.le (.l c0) (.l c0') = true
  m1 : ClosedCyc.le (.l c1) (.l c1') = true
  m2 : ClosedCyc.le (.l c2) (.l c2') = true

/-- **one side** -/
theorem side (a b d t : Nat) (ht : IsM t) (F0' F1 F2 : Prop) (n A D η c0 c1 c2 c0' c1' c2' : Nat) (N : Nm A D η c0 c1 c2 c0' c1' c2')
    (h : Qs g s a b d t F0' F1 F2 (n ≠ 0) c0 c1 c2 A) :
    Qs g s a b d (up t n) F0' F1 F2 (n ≠ 0) c0' c1' c2' η ∧ MB g (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (up t n)) (ratR.add (ratR.mul (l A) s) (ratR.mul (l A) s)) := by
  obtain ⟨x0, x1, x2, x3, ⟨p0, p1, p2, p3⟩, L, h0, h1, h2, h3⟩ := h
  have As := ratO.mul_nonneg _ _ (lnn A) hs
  cases n with
  | zero =>
    have m : ∀ (c c' : Nat) (x : Q), ClosedCyc.le (.l c) (.l c') = true → ratO.le x (ratR.mul (l c) s) → ratO.le x (ratR.mul (l c') s) := fun c c' x e hx =>
      ratO.le_trans _ _ _ hx (GramCorr.mr _ _ _ (le_dec (.l c) (.l c') e) hs)
    exact ⟨⟨x0, x1, x2, x3, ⟨p0, p1, p2, p3⟩, L, fun f => m _ _ _ N.m0 (h0 f), fun f => m _ _ _ N.m1 (h1 f), fun f => m _ _ _ N.m2 (h2 f), fun f => absurd rfl f⟩,
      mb_mono g hg _ _ _ _ _ _ _ _ ratR.zero _ (add_nn _ _ As As) (fun _ _ => me_rf _ _)⟩
  | succ n =>
    have hx3 := h3 (fun e => Nat.noConfusion e)
    have B := pf_nb (bb (a, b, d, t)) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ F0 (b2 g) (b2_nn g hg)
    have L' : Lz g (a, b, d, t) x0 x1 x2 (ratR.mul (l A) s) :=
      ⟨L.l0, L.l1, L.l2, le_tran _ _ _ L.l3 (cm_mono _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) hx3) _ B)⟩
    have q1 : ratO.le (ratR.mul s s) (l 1) := ratO.le_trans _ _ _ (FreeIter.q2_le _ _ hs hT) (le_dec (.mul (.l 10) (.l 10)) (.l 1) (by decide +kernel))
    have yn : ratO.le ratR.zero (ratR.mul (l D) (ratR.mul s s)) := ratO.mul_nonneg _ _ (lnn D) (SphPos.sq0 s)
    have g1 := n1 (l A) (l D) (l 1) s (lnn _) q1 (le_dec (.add (.mul (.l A) (.l A)) (.mul (.mul (.l D) (.mul (.l A) (.l A))) (.l 1))) (.add (.l D) (.l D)) N.one)
    have y1 : ratO.le (ratR.mul (l D) (ratR.mul s s)) (ratR.mul (l η) s) := by
      have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (lnn D) hs) (UVRec.to_sub ratR ratO _ _ hT)
      have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.mul (.l D) (.l 10)) (.l η) N.lin)) hs
      apply UVRec.of_sub ratR ratO
      refine ratO.le_trans _ _ _ (add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
      change ratR.add _ (ratR.mul (ratR.add (l η) (ratR.neg (ratR.mul (l D) (l 10)))) s) = _
      generalize l D = u
      generalize l 10 = v
      generalize l η = w
      lib_ring
    generalize ratR.mul (l D) (ratR.mul s s) = y at *
    have S := lstep g hg a b d t x0 x1 x2 _ (fx x0 y) (fx x1 y) (fx x2 y) y L' p0 p1 p2 yn g1 (R2aAbs.leq ratR ratO _ _ (fx_eq x0 y).symm) (R2aAbs.leq ratR ratO _ _ (fx_eq x1 y).symm)
      (R2aAbs.leq ratR ratO _ _ (fx_eq x2 y).symm)
    have K : ∀ (c c' : Nat) (x : Q), ratO.le ratR.zero x →
        ClosedCyc.le (.add (.add (.add (.l c) (.l c)) (.mul (.mul (.l c) (.l c)) (.l 10))) (.mul (.l η) (.mul (.add .o (.mul (.l c) (.l 10))) (.add .o (.mul (.l c) (.l 10)))))) (.l c') = true →
        ratO.le x (ratR.mul (l c) s) → ratO.le (fx x y) (ratR.mul (l c') s) := fun c c' x px e hx =>
      fx_le s x y c η c' hs hT px yn hx y1
        (le_dec (.add (.add (.add (.l c) (.l c)) (.mul (.mul (.l c) (.l c)) (.l 10))) (.mul (.l η) (.mul (.add .o (.mul (.l c) (.l 10))) (.add .o (.mul (.l c) (.l 10)))))) (.l c') e)
    obtain ⟨i, ei⟩ := ht
    have sm : ratO.le (ratR.mul (l A) s) (l 5000) := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn A) hT) (le_dec (.mul (.l A) (.l 10)) (.l 5000) N.half)
    exact ⟨⟨fx x0 y, fx x1 y, fx x2 y, y, ⟨fx_nn _ _ p0 yn, fx_nn _ _ p1 yn, fx_nn _ _ p2 yn, yn⟩, S, fun f => K _ _ _ p0 N.k0 (h0 f), fun f => K _ _ _ p1 N.k1 (h1 f),
      fun f => K _ _ _ p2 N.k2 (h2 f), fun _ => y1⟩, st3 g hg i t ei a b d x0 x1 x2 _ L' As sm⟩

/-- **every side once** -/
theorem round (a b d t : Nat) (ha : IsM a) (hb : IsM b) (hd : IsM d) (ht : IsM t) (n0 n1 n2 n3 : Nat)
    (h : Qs g s a b d t (n0 ≠ 0) (n1 ≠ 0) (n2 ≠ 0) (n3 ≠ 0) 10000 10000 10000 10000) :
    Qs g s (up a n0) (up b n1) (up d n2) (up t n3) (n0 ≠ 0) (n1 ≠ 0) (n2 ≠ 0) (n3 ≠ 0) 1000 1000 1000 1000 ∧
      MB g (sd a, sd b, sd d, sd t) (sd (up a n0), sd (up b n1), sd (up d n2), sd (up t n3)) (ratR.mul (l 374000) s) := by
  obtain ⟨q1, m1⟩ := side g hg s hs hT a b d t ht _ _ _ n3 10000 5010 6 10000 10000 10000 22000 22000 22000 (by constructor <;> decide +kernel) h
  obtain ⟨q2, m2⟩ := side g hg s hs hT b a (up t n3) d hd _ _ _ n2 22000 24300 25 22000 22000 6 48400 48400 38 (by constructor <;> decide +kernel) (qs_a q1)
  obtain ⟨q3, m3⟩ := side g hg s hs hT (up t n3) (up d n2) b a ha _ _ _ n0 48400 117500 118 38 25 48400 196 196 106480 (by constructor <;> decide +kernel) (qs_b q2)
  obtain ⟨q4, m4⟩ := side g hg s hs hT (up d n2) (up t n3) (up a n0) b hb _ _ _ n1 106480 571000 572 196 196 118 1000 1000 1000 (by constructor <;> decide +kernel) (qs_a q3)
  refine ⟨?_, ?_⟩
  · obtain ⟨x0, x1, x2, x3, p, L, h0, h1, h2, h3⟩ := qs_b q4
    exact ⟨x0, x1, x2, x3, p, L, h0, fun f => ratO.le_trans _ _ _ (h1 f) (GramCorr.mr _ _ _ (le_dec (.l 572) (.l 1000) (by decide +kernel)) hs), h2, h3⟩
  · have r2 := mbA g _ a b d (up t n3) a b (up d n2) (up t n3) m2
    have r3 := mbA g _ a b (up d n2) (up t n3) (up a n0) b (up d n2) (up t n3) (mbB g _ b a (up t n3) (up d n2) b (up a n0) (up t n3) (up d n2) m3)
    have r4 := mbB g _ (up a n0) b (up d n2) (up t n3) (up a n0) (up b n1) (up d n2) (up t n3) m4
    refine mb_mono g hg _ _ _ _ _ _ _ _ _ _ ?_ (mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 r2) (mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3 r4))
    have c := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.add (.add (.add (.l 10000) (.l 10000)) (.add (.l 22000) (.l 22000))) (.add (.add (.l 48400) (.l 48400)) (.add (.l 106480) (.l 106480))))
      (.l 374000) (by decide +kernel))) hs
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_)
    change ratR.mul (ratR.add (l 374000) (ratR.neg (ratR.add (ratR.add (ratR.add (l 10000) (l 10000)) (ratR.add (l 22000) (l 22000))) (ratR.add (ratR.add (l 48400) (l 48400)) (ratR.add (l 106480) (l 106480)))))) s = _
    generalize l 374000 = v
    generalize l 10000 = u1
    generalize l 22000 = u2
    generalize l 48400 = u3
    generalize l 106480 = u4
    lib_ring

end

theorem num (s : Q) (hs : ratO.le ratR.zero s) : ratO.le (ratR.add (ratR.mul (l 374000) s) (ratR.mul (l 420000) (ratR.mul (l 1000) s))) (ratR.mul (l 420000) s) := by
  have c := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.add (.l 374000) (.mul (.l 420000) (.l 1000))) (.l 420000) (by decide +kernel))) hs
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_)
  change ratR.mul (ratR.add (l 420000) (ratR.neg (ratR.add (l 374000) (ratR.mul (l 420000) (l 1000))))) s = _
  generalize l 420000 = u
  generalize l 374000 = v
  generalize l 1000 = w
  lib_ring

theorem le0 : ∀ n, n ≤ 0 → n = 0
  | 0, _ => rfl
  | n + 1, h => absurd h (Nat.not_succ_le_zero n)

/-- **all shapes** -/
theorem shape (g : Q) (hg : ratO.le ratR.zero g) : ∀ (N : Nat) (s : Q), ratO.le ratR.zero s → ratO.le s (l 10) → ∀ a b d t, IsM a → IsM b → IsM d → IsM t →
    ∀ n0 n1 n2 n3, n0 ≤ N → n1 ≤ N → n2 ≤ N → n3 ≤ N → Qs g s a b d t (n0 ≠ 0) (n1 ≠ 0) (n2 ≠ 0) (n3 ≠ 0) 10000 10000 10000 10000 →
    MB g (sd a, sd b, sd d, sd t) (sd (ClosedCyc.dn a n0), sd (ClosedCyc.dn b n1), sd (ClosedCyc.dn d n2), sd (ClosedCyc.dn t n3)) (ratR.mul (l 420000) s)
  | 0, s, hs, _, a, b, d, t, _, _, _, _, n0, n1, n2, n3, e0, e1, e2, e3, _ => by
    rw [le0 _ e0, le0 _ e1, le0 _ e2, le0 _ e3]
    exact mb_mono g hg _ _ _ _ _ _ _ _ ratR.zero _ (ratO.mul_nonneg _ _ (lnn _) hs) (fun _ _ => me_rf _ _)
  | N + 1, s, hs, hT, a, b, d, t, ha, hb, hd, ht, n0, n1, n2, n3, e0, e1, e2, e3, h => by
    obtain ⟨q, m⟩ := round g hg s hs hT a b d t ha hb hd ht n0 n1 n2 n3 h
    have s0 := ratO.mul_nonneg _ _ (lnn 1000) hs
    have s1 : ratO.le (ratR.mul (l 1000) s) (l 10) := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) hT) (le_dec (.mul (.l 1000) (.l 10)) (.l 10) (by decide +kernel))
    have w : ∀ x : Q, ratO.le x (ratR.mul (l 1000) s) → ratO.le x (ratR.mul (l 10000) (ratR.mul (l 1000) s)) := fun x hx =>
      ratO.le_trans _ _ _ hx (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (GramCorr.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) s0))
    have q' : Qs g (ratR.mul (l 1000) s) (up a n0) (up b n1) (up d n2) (up t n3) (Nat.pred n0 ≠ 0) (Nat.pred n1 ≠ 0) (Nat.pred n2 ≠ 0) (Nat.pred n3 ≠ 0) 10000 10000 10000 10000 := by
      obtain ⟨x0, x1, x2, x3, p, L, h0, h1, h2, h3⟩ := q
      exact ⟨x0, x1, x2, x3, p, L, fun f => w _ (h0 (pd_ne _ f)), fun f => w _ (h1 (pd_ne _ f)), fun f => w _ (h2 (pd_ne _ f)), fun f => w _ (h3 (pd_ne _ f))⟩
    have r := shape g hg N _ s0 s1 _ _ _ _ (isM_up a ha n0) (isM_up b hb n1) (isM_up d hd n2) (isM_up t ht n3) _ _ _ _ (pd N _ e0) (pd N _ e1) (pd N _ e2) (pd N _ e3) q'
    rw [dn_up, dn_up, dn_up, dn_up] at r
    exact mb_mono g hg _ _ _ _ _ _ _ _ _ _ (num s hs) (mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ m r)

/-! ## after a closed box -/

theorem ep_sm : ∀ j, ratO.le (ep (j + 3)) (l 10)
  | 0 => by
    have k : ∀ (x : Q) (n m : Nat), ratO.le ratR.zero x → ratO.le x (l n) → ClosedCyc.le (.mul (.l 648300) (.mul (.l n) (.l n))) (.l m) = true → ratO.le (ratR.mul (l 648300) (ratR.mul x x)) (l m) :=
      fun x n m h0 h c => ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) (FreeIter.q2_le _ _ h0 h)) (le_dec (.mul (.l 648300) (.mul (.l n) (.l n))) (.l m) c)
    have e1 : ratO.le (ep 1) (l 65) := k _ 100 65 (ep_nn 0) (ep_le 0) (by decide +kernel)
    have e2 : ratO.le (ep 2) (l 28) := k _ 65 28 (ep_nn 1) e1 (by decide +kernel)
    exact k _ 28 10 (ep_nn 2) e2 (by decide +kernel)
  | j + 1 => ratO.le_trans _ _ _ (ep_dn (j + 3)) (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) (ep_sm j)) (le_dec (.mul (.l 6483) (.l 10)) (.l 10) (by decide +kernel)))

theorem le_sum4 (a b c d : Nat) : a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧ c ≤ a + b + c + d ∧ d ≤ a + b + c + d :=
  ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)) (Nat.le_add_right _ d), Nat.le_trans (Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c)) (Nat.le_add_right _ d),
    Nat.le_trans (Nat.le_add_left c _) (Nat.le_add_right _ d), Nat.le_add_left d _⟩

/-- the box with the sides c doubled n0, n1, n2, n3 times -/
abbrev sh (c n0 n1 n2 n3 : Nat) : St := (sd (ClosedCyc.dn c n0), sd (ClosedCyc.dn c n1), sd (ClosedCyc.dn c n2), sd (ClosedCyc.dn c n3))

/-- **the mean does not depend on the shape, up to an error exponentially small in the smallest side** -/
theorem shape_lim (g : Q) (hg : ratO.le ratR.zero g) (i r : Nat) (hr : r = Mj (i + 2)) (h : Start g (r, r, r, r)) (j n0 n1 n2 n3 : Nat) :
    MB g (sh (ClosedCyc.dn r (j + 3)) 0 0 0 0) (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) (ratR.mul (l 420000) (ep (j + 3))) := by
  have c : IsM (ClosedCyc.dn r (j + 3)) := ⟨i + (j + 3), by
    rw [hr, dn_mj]
    exact congrArg Mj (by lib_nat)⟩
  have L := exp_loss g hg r h (j + 3)
  have e0 := ep_nn (j + 3)
  have w : ratO.le (ep (j + 3)) (ratR.mul (l 10000) (ep (j + 3))) :=
    ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (GramCorr.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) e0)
  obtain ⟨u0, u1, u2, u3⟩ := le_sum4 n0 n1 n2 n3
  exact shape g hg (n0 + n1 + n2 + n3) _ e0 (ep_sm j) _ _ _ _ c c c c n0 n1 n2 n3 u0 u1 u2 u3 ⟨_, _, _, _, ⟨e0, e0, e0, e0⟩, L, fun _ => w, fun _ => w, fun _ => w, fun _ => w⟩

theorem me_sy {a A c B : Sq} {e : Q} (h : Me a A c B e) : Me c B a A e :=
  ⟨ClosedStep.le_cg _ _ _ _ (fun _ => rfl) (fun m => congrArg (fun t => ratR.add (ratR.mul (a m) (B m)) (ratR.mul e t)) (ratR.mul_comm (A m) (B m))) h.lo,
    ClosedStep.le_cg _ _ _ _ (fun _ => rfl) (fun m => congrArg (fun t => ratR.add (ratR.mul (c m) (A m)) (ratR.mul e t)) (ratR.mul_comm (A m) (B m))) h.up⟩

/-- **two boxes of any shapes** -/
theorem shape_two (g : Q) (hg : ratO.le ratR.zero g) (i r : Nat) (hr : r = Mj (i + 2)) (h : Start g (r, r, r, r)) (j n0 n1 n2 n3 k0 k1 k2 k3 : Nat) :
    MB g (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) (sh (ClosedCyc.dn r (j + 3)) k0 k1 k2 k3) (ratR.add (ratR.mul (l 420000) (ep (j + 3))) (ratR.mul (l 420000) (ep (j + 3)))) :=
  mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun p hp => me_sy (shape_lim g hg i r hr h j n0 n1 n2 n3 p hp)) (shape_lim g hg i r hr h j k0 k1 k2 k3)

/-- **small β, no further hypothesis** -/
theorem shape_small : ∃ G0, Pos ratR ratO G0 ∧ ∃ k, ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 →
    ∃ r, (∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j)) ∧ ∀ j n0 n1 n2 n3 k0 k1 k2 k3,
      MB g (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) (sh (ClosedCyc.dn r (j + 3)) k0 k1 k2 k3) (ratR.add (ratR.mul (l 420000) (ep (j + 3))) (ratR.mul (l 420000) (ep (j + 3)))) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  refine ⟨G0, p0, k, fun g hg hl => ?_⟩
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k (h g hg hl)
  have s := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  exact ⟨_, fun j => ClosedCyc.sd_pow _ _ e5 j, fun j => shape_two g hg (k + 3) _ (sd_inj _ _ (e5.trans (mj_pow (k + 3 + 2)).symm)) s j⟩

end ShapeLim

#print axioms ShapeLim.fx_le
#print axioms ShapeLim.side
#print axioms ShapeLim.round
#print axioms ShapeLim.shape
#print axioms ShapeLim.shape_lim
#print axioms ShapeLim.shape_two
#print axioms ShapeLim.shape_small
