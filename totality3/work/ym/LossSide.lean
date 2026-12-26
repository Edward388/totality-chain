/-
  ym/LossSide — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the law of ym/LossFall from the three space sides alone.
  Write u(h, s) = Z0(h)² / Z0(s), h the half of s in the time direction 0.
    time_step    doubling the time first does not raise the loss: u(T, 2T) ≤ u(T/2, T), all other sides equal
    side_loss    **doubling one space side of h and s, to h' and s', gives exactly u(h', s') = u(h, s)² u1(s) / u1(h)², where
                 u1(h) = Z0(h)² / Z0(h') and u1(s) = Z0(s)² / Z0(s') are the losses in that side**; here as an inequality
                 between bounds, for any four boxes with sides at least 2
    Sp           one such step from a bound u to a bound u'
    SideFall     if the loss is at most u, then from some bound u0 of the same loss three such steps, one for each space side, lead to
                 u − d, for every d with d u^p ≤ κ.  The bound u0 is chosen freely, because a step squares the error of the bound:
                 asked from every bound u the condition would be false
    fall_of      **SideFall gives the law Fall, hence OneCell**
  Meaning: Z0(h') has the time T/2 of h, so the step gains when the loss of the short box h in the space side is large compared
  with the square root of the loss of s.
  Status: SideFall is not proved here.  Lean 4 core only, no axioms.
-/
import ym.LossFall
import ym.LossGap

namespace LossSide

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open YMChain (Pos)
open LinkIntegral (pwR)
open LossSplit (hq hq_eq hb fb hb_big fb_big)
open LossFall (Ls Fall fq)
open LossGap (Lo Up)

/-- the order of the sides may be reversed -/
theorem rev (a b c d : Nat) (β : Q) (m : Nat) : PF (a, b, c, d) F0 β m = PF (d, c, b, a) F0 β m :=
  (swB_0 (a, b, c, d) β m).trans (swA_0 (c, d, a, b) β m)

/-- the box with the time doubled -/
def tb (n : Nat) : St := (sd (dd n), sd n, sd n, sd n)

/-- **doubling the time does not raise the loss** -/
theorem time_step (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (u : Q) (h : Up (hb n) (fb n) F0 g u) : Up (fb n) (tb n) F0 g u := by
  have e1 : ∀ m, An (sd n, sd n, sd n) g s0 (dd n) m = PF (hb n) F0 (b2 g) m := fun m => (pn_0 m (sd n, sd n, sd n) (dd n) g).trans (rev (sd n) (sd n) (sd n) (hd n) _ m)
  have e2 : ∀ m, An (sd n, sd n, sd n) g s0 (dd (dd n)) m = PF (fb n) F0 (b2 g) m := fun m => (pn_0 m (sd n, sd n, sd n) (dd (dd n)) g).trans (rev (sd n) (sd n) (sd n) (sd n) _ m)
  have e3 : ∀ m, An (sd n, sd n, sd n) g s0 (dd (dd (dd n))) m = PF (tb n) F0 (b2 g) m := fun m => (pn_0 m (sd n, sd n, sd n) (dd (dd (dd n))) g).trans (rev (sd n) (sd n) (sd n) (sd (dd n)) _ m)
  have a : Loss (sd n, sd n, sd n) g s0 u n := le_cg _ _ _ _ (fun m => congrArg (fun t => ratR.mul t t) (e1 m).symm) (fun m => congrArg (ratR.mul u) (e2 m).symm) h
  have b := loss_next (sd n, sd n, sd n) g s0 hg s0_ab ⟨sd_big n, sd_big n, sd_big n⟩ u n a
  exact le_cg _ _ _ _ (fun m => congrArg (fun t => ratR.mul t t) (e2 m)) (fun m => congrArg (ratR.mul u) (e3 m)) b

/-- **doubling a space side** -/
theorem side_loss (h h' s s' : St) (b1 : Big h) (b2' : Big h') (b3 : Big s) (b4 : Big s') (g : Q) (hg : ratO.le ratR.zero g) (u u' v w : Q)
    (hu : ratO.le ratR.zero u) (hv : Pos ratR ratO v) (e : ratO.le (ratR.mul (ratR.mul u u) w) (ratR.mul (ratR.mul v v) u'))
    (a : Up h s F0 g u) (l : Lo h h' F0 g v) (k : Up s s' F0 g w) : Up h' s' F0 g u' := by
  have z1 := pf_nb h b1 F0 (b2 g) (b2_nn g hg)
  have z2 := pf_nb h' b2' F0 (b2 g) (b2_nn g hg)
  have z3 := pf_nb s b3 F0 (b2 g) (b2_nn g hg)
  have z4 := pf_nb s' b4 F0 (b2 g) (b2_nn g hg)
  have q := le_tran _ _ _ l a
  have q2 := sq_le _ _ (nb_cm v hv.1 _ z2) (nb_cm u hu _ z3) q
  have q3 := le_cg _ _ _ _ (fun m => sq_cm v _ m) (fun m => sq_cm u _ m) q2
  have q4 := cm_le (ratR.mul u u) (SphPos.sq0 u) _ _ k
  have q5 := le_tran _ _ _ q3 (le_tran _ _ _ q4 (le_eq _ _ (cm_cm _ _ _)))
  have q6 := le_tran _ _ _ q5 (cm_mono _ _ e _ z4)
  exact cm_cancel (ratR.mul v v) ⟨SphPos.sq0 v, GainLoss.pos_ne _ _ hv hv⟩ _ _ (le_cg _ _ _ _ (fun _ => rfl) (fun m => (cm_cm _ _ _ m).symm) q6)

/-- the step of the bound from u to u' when h, s become h', s' -/
def Sp (h h' s s' : St) (g u u' : Q) : Prop := ∃ v w, Pos ratR ratO v ∧ ratO.le (ratR.mul (ratR.mul u u) w) (ratR.mul (ratR.mul v v) u') ∧ Lo h h' F0 g v ∧ Up s s' F0 g w

/-- the short box after j space sides are doubled, and the long one -/
def h1 (n : Nat) : St := (sd n, sd (dd n), sd n, sd n)
def h2 (n : Nat) : St := (sd n, sd (dd n), sd (dd n), sd n)
def s1 (n : Nat) : St := (sd (dd n), sd (dd n), sd n, sd n)
def s2 (n : Nat) : St := (sd (dd n), sd (dd n), sd (dd n), sd n)

/-- **the three space sides together lower the loss (open)** -/
def SideFall (κ : Q) (p : Nat) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k n, k0 ≤ k → sd n = 2 ^ k → ∀ u d : Q, ratO.le (l 10170) u → ratO.le ratR.zero d →
  ratO.le (ratR.mul d (pwR ratR u p)) κ → Up (fb n) (tb n) F0 g u → ∃ u0 u1 u2, ratO.le ratR.zero u0 ∧ ratO.le ratR.zero u1 ∧ ratO.le ratR.zero u2 ∧
    Up (fb n) (tb n) F0 g u0 ∧ Sp (fb n) (h1 n) (tb n) (s1 n) g u0 u1 ∧ Sp (h1 n) (h2 n) (s1 n) (s2 n) g u1 u2 ∧ Sp (h2 n) (hb (dd n)) (s2 n) (fb (dd n)) g u2 (ratR.add u (ratR.neg d))

theorem dbl_eq (n k : Nat) (e : sd n = 2 ^ (k + 2)) : hq (k + 1) = hb (dd n) ∧ fq (k + 1) = fb (dd n) := by
  have e1 : 2 ^ (k + 1 + 1) = hd (dd n) := e.symm
  have e2 : 2 ^ (k + 1 + 2) = sd (dd n) := by
    show 2 ^ (k + 2) * 2 = sd (dd n)
    rw [← e]
    show (n + n + 1 + (n + n + 1) + 1 + 1) * 2 = (n + n + 1 + (n + n + 1) + 1) + (n + n + 1 + (n + n + 1) + 1) + 1 + 1
    lib_nat
  unfold hq fq hb fb
  rw [e1, e2]
  exact ⟨rfl, rfl⟩

/-- **the law from the space sides** -/
theorem fall_of (κ : Q) (p : Nat) (F : SideFall κ p) : Fall κ p := fun g hg => by
  obtain ⟨k0, H⟩ := F g hg
  refine ⟨k0, fun k hk u d hu hd hdu f => ?_⟩
  obtain ⟨n, e, b⟩ := hq_eq k
  have f0 : Up (hb n) (fb n) F0 g u := by
    have f1 := f
    unfold Ls fq at f1
    rw [b, ← e] at f1
    exact f1
  have t := time_step g hg n u f0
  obtain ⟨u0, u1, u2, n0, n1, n2, t0, ⟨v, w, hv, c, lo, up⟩, ⟨v', w', hv', c', lo', up'⟩, ⟨v'', w'', hv'', c'', lo'', up''⟩⟩ :=
    H (k + 2) n (Nat.le_trans hk (Nat.le_add_right k 2)) e u d hu hd hdu t
  have B1 : Big (h1 n) := ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have B2 : Big (h2 n) := ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have B3 : Big (s1 n) := ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have B4 : Big (s2 n) := ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have B5 : Big (tb n) := ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have r1 := side_loss _ _ _ _ (fb_big n) B1 B5 B3 g hg _ _ v w n0 hv c t0 lo up
  have r2 := side_loss _ _ _ _ B1 B2 B3 B4 g hg _ _ v' w' n1 hv' c' r1 lo' up'
  have r3 := side_loss _ _ _ _ B2 (hb_big (dd n)) B4 (fb_big (dd n)) g hg _ _ v'' w'' n2 hv'' c'' r2 lo'' up''
  obtain ⟨q1, q2⟩ := dbl_eq n k e
  unfold Ls
  rw [q1, q2]
  exact r3

theorem one_side (κ : Q) (p : Nat) (hκ : Pos ratR ratO κ) (F : SideFall κ p) : OneCell := LossFall.one_fall κ p hκ (fall_of κ p F)

end LossSide

#print axioms LossSide.rev
#print axioms LossSide.time_step
#print axioms LossSide.side_loss
#print axioms LossSide.dbl_eq
#print axioms LossSide.fall_of
#print axioms LossSide.one_side
