/-
  ym/ExpLoss — T45, CL1-b3 step 4b and CL3: from one closed box on, the losses are exponentially small in the side of the box.
  Lz g r x0 x1 x2 x3: on the box with sides sd r the loss under doubling the half of the side i is at most 1 + xi (no flux).
    lstep     one doubling of the side 3: x3 becomes y with 2 ≤ (1 + y)(2 − x3²), the others xi' with (1 + xi)² (1 + y) ≤ 1 + xi'
    cyc_eps   **all four losses at most 1 + ε with ε ≤ 1/100: after doubling all four sides they are at most 1 + 64.83 ε²**
    exp_loss  **so after j doublings of all sides they are at most 1 + ep j, with 64.83 ep j = 0.6483^(2^j)**
    exp_ls    the same from the condition of ym/ClosedOne on one box;  exp_small: for small β with no further hypothesis
  2^j is the ratio of the sides: 0.6483^(L / L0).  The statement is about the losses only; its form for the connected correlations
  (through ym/SliceCorr) is not in this file.  That some box closes is OneCell; it is proved for small β only.
  Lean 4 core only, no axioms.
-/
import ym.TimeDecay
import ym.FreeIter

namespace ExpLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct LimLe GSeq BoxDbl SideLim LossLim FluxSwap ClosedStep ClosedCyc ClosedOne
open TwistBox (St)
open YMChain (Pos)
open LossFall (Ls)
open LossSplit (hb fb)
open TimeDecay (pw)

/-- 1 + x -/
abbrev o1 (x : Q) : Q := ratR.add ratR.one x

/-- **the four losses** -/
structure Lz (g : Q) (r : St) (x0 x1 x2 x3 : Q) : Prop where
  l0 : Le (sq (PF (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm (o1 x0) (PF (bb r) F0 (b2 g)))
  l1 : Le (sq (PF (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm (o1 x1) (PF (bb r) F0 (b2 g)))
  l2 : Le (sq (PF (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm (o1 x2) (PF (bb r) F0 (b2 g)))
  l3 : Le (sq (PF (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2) F0 (b2 g))) (cm (o1 x3) (PF (bb r) F0 (b2 g)))

/-! ## numbers -/

/-- the loss of the doubled side -/
theorem n1 (β δ T e : Q) (hd : ratO.le ratR.zero δ) (hs : ratO.le (ratR.mul e e) T)
    (hc : ratO.le (ratR.add (ratR.mul β β) (ratR.mul (ratR.mul δ (ratR.mul β β)) T)) (ratR.add δ δ)) :
    ratO.le (ratR.add ratR.one ratR.one) (ratR.mul (o1 (ratR.mul δ (ratR.mul e e))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.mul β e) (ratR.mul β e))))) := by
  have s0 := SphPos.sq0 e
  have a := ratO.mul_nonneg _ _ s0 (UVRec.to_sub ratR ratO _ _ hc)
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ s0 (ratO.mul_nonneg _ _ hd (SphPos.sq0 β))) (UVRec.to_sub ratR ratO _ _ hs)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold o1
  lib_ring

/-- the losses of the other sides -/
theorem n2 (α η γ T s y : Q) (ha : ratO.le ratR.zero α) (he : ratO.le ratR.zero η) (hs : ratO.le ratR.zero s) (hT : ratO.le s T) (hy : ratO.le y (ratR.mul η s))
    (hc : ratO.le (ratR.add (ratR.add (ratR.add α α) (ratR.mul (ratR.mul α α) T)) (ratR.mul η (ratR.mul (o1 (ratR.mul α T)) (o1 (ratR.mul α T))))) γ) :
    ratO.le (ratR.mul (ratR.mul (o1 (ratR.mul α s)) (o1 (ratR.mul α s))) (o1 y)) (o1 (ratR.mul γ s)) := by
  have T0 := ratO.le_trans _ _ _ hs hT
  have a := ratO.mul_nonneg _ _ hs (UVRec.to_sub ratR ratO _ _ hc)
  have c1 := SphPos.sq0 α
  have c2 := ratO.mul_nonneg _ _ he ha
  have c3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ he c1) (LimLe.add_nn _ _ T0 hs)
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hs (UVRec.to_sub ratR ratO _ _ hT)) (LimLe.add_nn _ _ (LimLe.add_nn _ _ c1 (LimLe.add_nn _ _ c2 c2)) c3)
  have d := ratO.mul_nonneg _ _ (SphPos.sq0 (o1 (ratR.mul α s))) (UVRec.to_sub ratR ratO _ _ hy)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a b) d) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold o1
  lib_ring

/-! ## one doubling -/

section
attribute [local irreducible] sd hd

theorem ex_a (g : Q) (r : St) (x0 x1 x2 x3 : Q) (h : Lz g r x0 x1 x2 x3) : Lz g (wA r) x1 x0 x3 x2 := by
  have z := swA_0 (bb r) (b2 g)
  exact {
    l0 := xl (swA_0 (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l1
    l1 := xl (swA_0 (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l0
    l2 := xl (swA_0 (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2) (b2 g)) z h.l3
    l3 := xl (swA_0 (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l2 }

theorem ex_b (g : Q) (r : St) (x0 x1 x2 x3 : Q) (h : Lz g r x0 x1 x2 x3) : Lz g (wB r) x2 x3 x0 x1 := by
  have z := swB_0 (bb r) (b2 g)
  exact {
    l0 := xl (swB_0 (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l2
    l1 := xl (swB_0 (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2) (b2 g)) z h.l3
    l2 := xl (swB_0 (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l0
    l3 := xl (swB_0 (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l1 }

end

/-- the fractions l n are not negative -/
theorem lnn (n : Nat) : ratO.le ratR.zero (l n) := le_dec .z (.l n) (by
  show isN ((Int.ofNat n * Int.ofNat 1 + (-(0 : Int)) * Int.ofNat 10000)) = true
  cases n with
  | zero => rfl
  | succ k => rfl)

theorem o1_nn (x : Q) (h : ratO.le ratR.zero x) : ratO.le ratR.zero (o1 x) := LimLe.add_nn _ _ one_nn h

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- **one doubling of the side 3** -/
theorem lstep (a b d t : Nat) (x0 x1 x2 x3 x0' x1' x2' y : Q) (h : Lz g (a, b, d, t) x0 x1 x2 x3) (p0 : ratO.le ratR.zero x0) (p1 : ratO.le ratR.zero x1)
    (p2 : ratO.le ratR.zero x2) (py : ratO.le ratR.zero y)
    (h1 : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul (o1 y) (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul x3 x3)))))
    (e0 : ratO.le (ratR.mul (ratR.mul (o1 x0) (o1 x0)) (o1 y)) (o1 x0')) (e1 : ratO.le (ratR.mul (ratR.mul (o1 x1) (o1 x1)) (o1 y)) (o1 x1'))
    (e2 : ratO.le (ratR.mul (ratR.mul (o1 x2) (o1 x2)) (o1 y)) (o1 x2')) : Lz g (a, b, d, dd t) x0' x1' x2' y := by
  have hβ := b2_nn g hg
  have B : ∀ (s : St) (_ : Big s), Nb (PF s F0 (b2 g)) := fun s hs => pf_nb s hs F0 (b2 g) hβ
  have L1 : Big (bb (a, b, d, t)) := ⟨sd_big a, sd_big b, sd_big d, sd_big t⟩
  have L2 : Big (bb (a, b, d, dd t)) := ⟨sd_big a, sd_big b, sd_big d, sd_big (dd t)⟩
  have pn : ∀ n m, An (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd a, sd b, sd d) n g
  have lz : Loss (sd a, sd b, sd d) g s0 (ratR.add ratR.one x3) t :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd t) m).symm) (fun m => congrArg (ratR.mul (o1 x3)) (pn (dd (dd t)) m).symm) h.l3
  have G1 : Le (sq (PF (bb (a, b, d, t)) F0 (b2 g))) (cm (o1 y) (PF (bb (a, b, d, dd t)) F0 (b2 g))) :=
    gain _ _ (B _ L1) _ (o1 y) (o1_nn y py) h1 (le_cg _ _ _ _ (fun m => by rw [pn]; rfl) (fun m => by rw [pn, pn]; rfl) (loss_sq (sd a, sd b, sd d) g s0 hg s0_ab _ t lz))
  refine ⟨?_, ?_, ?_, G1⟩
  · exact other _ _ _ _ (B (hd a, sd b, sd d, sd t) ⟨hd_big a, sd_big b, sd_big d, sd_big t⟩) (B (hd a, sd b, sd d, sd (dd t)) ⟨hd_big a, sd_big b, sd_big d, sd_big (dd t)⟩) (B _ L1) (B _ L2)
      (o1 x0) (o1 x0') (o1 y) (o1_nn x0 p0) e0 h.l0 (dbl0 g hg (hd a, sd b, sd d) (dd t)) G1
  · exact other _ _ _ _ (B (sd a, hd b, sd d, sd t) ⟨sd_big a, hd_big b, sd_big d, sd_big t⟩) (B (sd a, hd b, sd d, sd (dd t)) ⟨sd_big a, hd_big b, sd_big d, sd_big (dd t)⟩) (B _ L1) (B _ L2)
      (o1 x1) (o1 x1') (o1 y) (o1_nn x1 p1) e1 h.l1 (dbl0 g hg (sd a, hd b, sd d) (dd t)) G1
  · exact other _ _ _ _ (B (sd a, sd b, hd d, sd t) ⟨sd_big a, sd_big b, hd_big d, sd_big t⟩) (B (sd a, sd b, hd d, sd (dd t)) ⟨sd_big a, sd_big b, hd_big d, sd_big (dd t)⟩) (B _ L1) (B _ L2)
      (o1 x2) (o1 x2') (o1 y) (o1_nn x2 p2) e2 h.l2 (dbl0 g hg (sd a, sd b, hd d) (dd t)) G1

theorem lweak (r : St) (x0 x1 x2 x3 c : Q) (h : Lz g r x0 x1 x2 x3) (h0 : ratO.le x0 c) (h1 : ratO.le x1 c) (h2 : ratO.le x2 c) (h3 : ratO.le x3 c) : Lz g r c c c c := by
  have B : Nb (PF (bb r) F0 (b2 g)) := pf_nb (bb r) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ F0 (b2 g) (b2_nn g hg)
  have k : ∀ x, ratO.le x c → Le (cm (o1 x) (PF (bb r) F0 (b2 g))) (cm (o1 c) (PF (bb r) F0 (b2 g))) := fun x hx => cm_mono _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) hx) _ B
  exact ⟨le_tran _ _ _ h.l0 (k _ h0), le_tran _ _ _ h.l1 (k _ h1), le_tran _ _ _ h.l2 (k _ h2), le_tran _ _ _ h.l3 (k _ h3)⟩

/-- **all four sides doubled** -/
theorem cyc_eps (a b d t : Nat) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) (h : Lz g (a, b, d, t) e e e e) :
    Lz g (dd d, dd t, dd a, dd b) (ratR.mul (l 648300) (ratR.mul e e)) (ratR.mul (l 648300) (ratR.mul e e)) (ratR.mul (l 648300) (ratR.mul e e)) (ratR.mul (l 648300) (ratR.mul e e)) := by
  have q0 := SphPos.sq0 e
  have q1 : ratO.le (ratR.mul e e) (l 1) := ratO.le_trans _ _ _ (FreeIter.q2_le _ _ he h1) (le_dec (.mul (.l 100) (.l 100)) (.l 1) (by decide +kernel))
  -- δ ε² ≤ η ε
  have lin1 : ∀ δ η : Q, ratO.le ratR.zero δ → ratO.le (ratR.mul δ (l 100)) η → ratO.le (ratR.mul δ (ratR.mul e e)) (ratR.mul η e) := fun δ η hd hh => by
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hd he) (UVRec.to_sub ratR ratO _ _ h1)
    have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hh) he
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize l 100 = u
    lib_ring
  have P : ∀ n s, ratO.le ratR.zero s → ratO.le ratR.zero (ratR.mul (l n) s) := fun n s hs => ratO.mul_nonneg _ _ (lnn n) hs
  have h' : Lz g (a, b, d, t) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) := by
    have w : ratO.le e (ratR.mul (l 10000) e) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul e).symm) (FreeIter.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) he)
    exact lweak g hg _ _ _ _ _ _ h w w w w
  -- first side
  have g1 := n1 (l 10000) (l 5001) (l 1) e (lnn _) q1 (le_dec (.add (.mul (.l 10000) (.l 10000)) (.mul (.mul (.l 5001) (.mul (.l 10000) (.l 10000))) (.l 1))) (.add (.l 5001) (.l 5001)) (by decide +kernel))
  have y1 := lin1 (l 5001) (l 51) (lnn _) (le_dec (.mul (.l 5001) (.l 100)) (.l 51) (by decide +kernel))
  have a1 := n2 (l 10000) (l 51) (l 20153) (l 100) e _ (lnn _) (lnn _) he h1 y1
    (le_dec (.add (.add (.add (.l 10000) (.l 10000)) (.mul (.mul (.l 10000) (.l 10000)) (.l 100))) (.mul (.l 51) (.mul (.add .o (.mul (.l 10000) (.l 100))) (.add .o (.mul (.l 10000) (.l 100)))))) (.l 20153) (by decide +kernel))
  have s1 := ex_a g _ _ _ _ _ (lstep g hg a b d t _ _ _ _ _ _ _ _ h' (P _ _ he) (P _ _ he) (P _ _ he) (P _ _ q0) g1 a1 a1 a1)
  -- second side
  have g2 := n1 (l 20153) (l 20312) (l 1) e (lnn _) q1 (le_dec (.add (.mul (.l 20153) (.l 20153)) (.mul (.mul (.l 20312) (.mul (.l 20153) (.l 20153))) (.l 1))) (.add (.l 20312) (.l 20312)) (by decide +kernel))
  have y2 := lin1 (l 20312) (l 204) (lnn _) (le_dec (.mul (.l 20312) (.l 100)) (.l 204) (by decide +kernel))
  have a2 := n2 (l 20153) (l 204) (l 40930) (l 100) e _ (lnn _) (lnn _) he h1 y2
    (le_dec (.add (.add (.add (.l 20153) (.l 20153)) (.mul (.mul (.l 20153) (.l 20153)) (.l 100))) (.mul (.l 204) (.mul (.add .o (.mul (.l 20153) (.l 100))) (.add .o (.mul (.l 20153) (.l 100)))))) (.l 40930) (by decide +kernel))
  have b2 := n2 (l 5001) (l 20312) (l 30320) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 5001) (.l 5001)) (.mul (.mul (.l 5001) (.l 5001)) (.l 1))) (.mul (.l 20312) (.mul (.add .o (.mul (.l 5001) (.l 1))) (.add .o (.mul (.l 5001) (.l 1)))))) (.l 30320) (by decide +kernel))
  have s2 := ex_b g _ _ _ _ _ (lstep g hg b a (dd t) d _ _ _ _ _ _ _ _ s1 (P _ _ he) (P _ _ he) (P _ _ q0) (P _ _ q0) g2 a2 a2 b2)
  -- third side
  have g3 := n1 (l 40930) (l 83840) (l 1) e (lnn _) q1 (le_dec (.add (.mul (.l 40930) (.l 40930)) (.mul (.mul (.l 83840) (.mul (.l 40930) (.l 40930))) (.l 1))) (.add (.l 83840) (.l 83840)) (by decide +kernel))
  have y3 := lin1 (l 83840) (l 839) (lnn _) (le_dec (.mul (.l 83840) (.l 100)) (.l 839) (by decide +kernel))
  have a3 := n2 (l 40930) (l 839) (l 84450) (l 100) e _ (lnn _) (lnn _) he h1 y3
    (le_dec (.add (.add (.add (.l 40930) (.l 40930)) (.mul (.mul (.l 40930) (.l 40930)) (.l 100))) (.mul (.l 839) (.mul (.add .o (.mul (.l 40930) (.l 100))) (.add .o (.mul (.l 40930) (.l 100)))))) (.l 84450) (by decide +kernel))
  have b3 := n2 (l 30320) (l 83840) (l 144550) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 30320) (.l 30320)) (.mul (.mul (.l 30320) (.l 30320)) (.l 1))) (.mul (.l 83840) (.mul (.add .o (.mul (.l 30320) (.l 1))) (.add .o (.mul (.l 30320) (.l 1)))))) (.l 144550) (by decide +kernel))
  have c3 := n2 (l 20312) (l 83840) (l 124510) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 20312) (.l 20312)) (.mul (.mul (.l 20312) (.l 20312)) (.l 1))) (.mul (.l 83840) (.mul (.add .o (.mul (.l 20312) (.l 1))) (.add .o (.mul (.l 20312) (.l 1)))))) (.l 124510) (by decide +kernel))
  have s3 := ex_a g _ _ _ _ _ (lstep g hg (dd t) (dd d) b a _ _ _ _ _ _ _ _ s2 (P _ _ q0) (P _ _ q0) (P _ _ he) (P _ _ q0) g3 b3 c3 a3)
  -- fourth side
  have g4 := n1 (l 84450) (l 357900) (l 1) e (lnn _) q1 (le_dec (.add (.mul (.l 84450) (.l 84450)) (.mul (.mul (.l 357900) (.mul (.l 84450) (.l 84450))) (.l 1))) (.add (.l 357900) (.l 357900)) (by decide +kernel))
  have a4 := n2 (l 124510) (l 357900) (l 648300) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 124510) (.l 124510)) (.mul (.mul (.l 124510) (.l 124510)) (.l 1))) (.mul (.l 357900) (.mul (.add .o (.mul (.l 124510) (.l 1))) (.add .o (.mul (.l 124510) (.l 1)))))) (.l 648300) (by decide +kernel))
  have b4 := n2 (l 144550) (l 357900) (l 648300) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 144550) (.l 144550)) (.mul (.mul (.l 144550) (.l 144550)) (.l 1))) (.mul (.l 357900) (.mul (.add .o (.mul (.l 144550) (.l 1))) (.add .o (.mul (.l 144550) (.l 1)))))) (.l 648300) (by decide +kernel))
  have c4 := n2 (l 83840) (l 357900) (l 648300) (l 1) (ratR.mul e e) _ (lnn _) (lnn _) q0 q1 (ratO.le_refl _)
    (le_dec (.add (.add (.add (.l 83840) (.l 83840)) (.mul (.mul (.l 83840) (.l 83840)) (.l 1))) (.mul (.l 357900) (.mul (.add .o (.mul (.l 83840) (.l 1))) (.add .o (.mul (.l 83840) (.l 1)))))) (.l 648300) (by decide +kernel))
  have s4 := lstep g hg (dd d) (dd t) (dd a) b _ _ _ _ _ _ _ _ s3 (P _ _ q0) (P _ _ q0) (P _ _ q0) (P _ _ q0) g4 a4 b4 c4
  exact lweak g hg _ _ _ _ _ _ s4 (ratO.le_refl _) (ratO.le_refl _) (ratO.le_refl _) (FreeIter.mr _ _ _ (le_dec (.l 357900) (.l 648300) (by decide +kernel)) q0)

end

/-! ## all doublings -/

/-- the excess after j doublings of all sides -/
def ep : Nat → Q
  | 0 => l 100
  | j + 1 => ratR.mul (l 648300) (ratR.mul (ep j) (ep j))

theorem ep_nn : ∀ j, ratO.le ratR.zero (ep j)
  | 0 => le_dec .z (.l 100) (by decide +kernel)
  | j + 1 => ratO.mul_nonneg _ _ (le_dec .z (.l 648300) (by decide +kernel)) (SphPos.sq0 _)

theorem ep_le : ∀ j, ratO.le (ep j) (l 100)
  | 0 => ratO.le_refl _
  | j + 1 => by
    have a := FreeIter.mr _ _ (l 648300) (FreeIter.q2_le _ _ (ep_nn j) (ep_le j)) (le_dec .z (.l 648300) (by decide +kernel))
    exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ratO.le_trans _ _ _ a (le_dec (.mul (.mul (.l 100) (.l 100)) (.l 648300)) (.l 100) (by decide +kernel)))

/-- **64.83 ep j = 0.6483^(2^j)** -/
theorem ep_eq : ∀ j, ratR.mul (l 648300) (ep j) = pw (l 6483) j
  | 0 => ratO.le_antisymm _ _ (le_dec (.mul (.l 648300) (.l 100)) (.l 6483) (by decide +kernel)) (le_dec (.l 6483) (.mul (.l 648300) (.l 100)) (by decide +kernel))
  | j + 1 => by
    show ratR.mul (l 648300) (ratR.mul (l 648300) (ratR.mul (ep j) (ep j))) = ratR.mul (pw (l 6483) j) (pw (l 6483) j)
    rw [← ep_eq j]
    generalize l 648300 = u
    generalize ep j = v
    lib_ring

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

theorem of_start (n : Nat) (h : Start g (n, n, n, n)) : Lz g (n, n, n, n) (l 100) (l 100) (l 100) (l 100) := by
  have B : Nb (PF (bb (n, n, n, n)) F0 (b2 g)) := pf_nb _ ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ F0 (b2 g) (b2_nn g hg)
  have k := cm_mono _ _ (le_dec (.l 10100) (.add .o (.l 100)) (by decide +kernel)) _ B
  exact ⟨le_tran _ _ _ h.l0 k, le_tran _ _ _ h.l1 k, le_tran _ _ _ h.l2 k, le_tran _ _ _ h.l3 k⟩

/-- **exponentially small losses** -/
theorem exp_loss (n : Nat) (h : Start g (n, n, n, n)) : ∀ j, Lz g (ClosedCyc.dn n j, ClosedCyc.dn n j, ClosedCyc.dn n j, ClosedCyc.dn n j) (ep j) (ep j) (ep j) (ep j)
  | 0 => of_start g hg n h
  | j + 1 => cyc_eps g hg _ _ _ _ (ep j) (ep_nn j) (ep_le j) (exp_loss n h j)

/-- **from the condition on one box** -/
theorem exp_ls (k : Nat) (h : Ls g k (l 10170)) : ∃ r, sd r = 2 ^ (k + 2 + 5) ∧ ∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j) ∧
    Le (sq (PF (hb (ClosedCyc.dn r j)) F0 (b2 g))) (cm (o1 (ep j)) (PF (fb (ClosedCyc.dn r j)) F0 (b2 g))) := by
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k h
  have s := FallIff.one_sym g hg n0 o
  have e5 := sd_pow n0 (k + 2) e0 5
  exact ⟨_, e5, fun j => ⟨sd_pow _ _ e5 j, (exp_loss g hg _ s j).l0⟩⟩

end

/-- **small β, no further hypothesis** -/
theorem exp_small : ∃ G0, Pos ratR ratO G0 ∧ ∃ k, ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∃ r, sd r = 2 ^ (k + 2 + 5) ∧ ∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j) ∧
    Le (sq (PF (hb (ClosedCyc.dn r j)) F0 (b2 g))) (cm (o1 (ep j)) (PF (fb (ClosedCyc.dn r j)) F0 (b2 g))) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  exact ⟨G0, p0, k, fun g hg hl => exp_ls g hg k (h g hg hl)⟩

end ExpLoss

#print axioms ExpLoss.n1
#print axioms ExpLoss.n2
#print axioms ExpLoss.lstep
#print axioms ExpLoss.cyc_eps
#print axioms ExpLoss.ep_le
#print axioms ExpLoss.ep_eq
#print axioms ExpLoss.exp_loss
#print axioms ExpLoss.exp_ls
#print axioms ExpLoss.exp_small
