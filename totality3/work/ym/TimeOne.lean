/-
  ym/TimeOne — T45C-g5' (time 1): the strong-coupling mass gap of ym/StrongGap for families at every time a ≥ 1.
  ym/StrongGap needs a ≥ 2 because of the clustering geometry in a periodic box.  At time 1 nothing new about the geometry
  is needed: with c(a, b) = ⟨S^a F · θS^b F⟩ − ⟨F⟩² (which depends on a + b only) the reflection form
      x² c(a, a) + 2xy c(a, a + k) + y² c(a + k, a + k) ≥ 0        (ym/RpForm.form_box)
  at (a, k) = (1, 2), (x, y) = (ρ², −1) and the gap at time 2 give c(2, 2) ≤ ρ² c(1, 1); at (a, k) = (1, t),
  (x, y) = (ρ^t, −1) and the gap at time 2 again they give c(1, 1 + t) ≤ ρ^t c(1, 1).  Only rational multiples of
  the correlations are added, so the argument runs on the box sequences with an error e → 0.
    LN, ln_of, ln_add, ln_scale, ln_ext   "eventually nonnegative up to every e > 0" along the boxes
    ln_gap2      the gap at times a ≥ 2 in this form (ym/LocInf.loc_gap)
    ln_c22       c(2,2) ≤ ρ² c(1,1)
    ln_gap1      c(1, 1 + t) ≤ ρ^t c(1, 1)
    vac_inf1, gap_vac1       the infinite-volume inequality for a ≥ 1, for one observable and for families
    StrongGap1, strong_gap1_holds   **the closed statement with a ≥ 1**
  Lean 4 core only, no axioms.
-/
import ym.RpForm
import ym.StrongGap

namespace TimeOne

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep WilsonMatch BoxLim BoxComp BoxConv ThetaShiftP LinkShift LinkMask LocBox LocFam LocInf LocAlg LocLin GapInf LocVac RpForm

/-- nonnegative up to every positive error, in every large box -/
def LN (A : Nat → RS) : Prop := ∀ e, qpos e → ∃ K0, ∀ K, K0 ≤ K → RNonneg (fun N => ratR.add (A K N) e)

theorem ln_of (A : Nat → RS) (K0 : Nat) (H : ∀ K, K0 ≤ K → RNonneg (A K)) : LN A := by
  intro e he
  refine ⟨K0, fun K hK t ht => ?_⟩
  obtain ⟨N0, hN0⟩ := H K hK t ht
  refine ⟨N0, fun N hN => ?_⟩
  have q : ratO.le (ratR.neg t) (A K N) := hN0 N hN
  show ratO.le (ratR.neg t) (ratR.add (A K N) e)
  exact leo _ _ _ (TMZ.nn_add ratR ratO _ _ (sbo q) (le0 he.1)) (by lib_ring)

theorem ln_ext (A B : Nat → RS) (K0 : Nat) (E : ∀ K, K0 ≤ K → ∀ N, A K N = B K N) (H : LN A) : LN B := by
  intro e he
  obtain ⟨K1, h1⟩ := H e he
  refine ⟨K0 + K1, fun K hK t ht => ?_⟩
  obtain ⟨N0, hN0⟩ := h1 K (Nat.le_trans (Nat.le_add_left _ _) hK) t ht
  refine ⟨N0, fun N hN => ?_⟩
  have q : ratO.le (ratR.neg t) (ratR.add (A K N) e) := hN0 N hN
  rw [E K (Nat.le_trans (Nat.le_add_right _ _) hK) N] at q
  exact q

theorem ln_add (A B : Nat → RS) (hA : LN A) (hB : LN B) : LN (fun K N => ratR.add (A K N) (B K N)) := by
  intro e he
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ed := LibCauchy.half_add ratR ratPos ratOF he
  generalize LibCauchy.half ratR ratPos ratOF e = d at hd ed
  obtain ⟨K1, h1⟩ := hA d hd
  obtain ⟨K2, h2⟩ := hB d hd
  refine ⟨K1 + K2, fun K hK t ht => ?_⟩
  have hs := LibCauchy.half_pos ratR ratPos ratOF ht
  have es := LibCauchy.half_add ratR ratPos ratOF ht
  generalize LibCauchy.half ratR ratPos ratOF t = s at hs es
  obtain ⟨N1, g1⟩ := h1 K (Nat.le_trans (Nat.le_add_right _ _) hK) s hs
  obtain ⟨N2, g2⟩ := h2 K (Nat.le_trans (Nat.le_add_left _ _) hK) s hs
  refine ⟨N1 + N2, fun N hN => ?_⟩
  have q1 : ratO.le (ratR.neg s) (ratR.add (A K N) d) := g1 N (Nat.le_trans (Nat.le_add_right _ _) hN)
  have q2 : ratO.le (ratR.neg s) (ratR.add (B K N) d) := g2 N (Nat.le_trans (Nat.le_add_left _ _) hN)
  show ratO.le (ratR.neg t) (ratR.add (ratR.add (A K N) (B K N)) e)
  rw [← es, ← ed]
  exact leo _ _ _ (TMZ.nn_add ratR ratO _ _ (sbo q1) (sbo q2)) (by lib_ring)

theorem ln_scale (c : Q) (hc : ratO.le ratR.zero c) (A : Nat → RS) (hA : LN A) : LN (fun K N => ratR.mul c (A K N)) := by
  intro e he
  obtain ⟨d, hd, hd0, _, hcd⟩ := GapPick.pick c e hc he.1 he.2
  obtain ⟨K1, h1⟩ := hA d ⟨hd, hd0⟩
  refine ⟨K1, fun K hK t ht => ?_⟩
  obtain ⟨s, hs, hs0, _, hcs⟩ := GapPick.pick c t hc ht.1 ht.2
  obtain ⟨N1, g1⟩ := h1 K hK s ⟨hs, hs0⟩
  refine ⟨N1, fun N hN => ?_⟩
  have q1 : ratO.le (ratR.neg s) (ratR.add (A K N) d) := g1 N hN
  show ratO.le (ratR.neg t) (ratR.add (ratR.mul c (A K N)) e)
  exact leo _ _ _ (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hc (sbo q1)) (sbo hcd)) (sbo hcs)) (by lib_ring)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap at times a ≥ 2** as a statement along the boxes -/
theorem ln_gap2 (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0) (a0 st : Nat)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r)) (hur : ratO.le (pwR ratR u st) (ratR.mul r r)) :
    LN (fun K N => ratR.add (ratR.mul r (cc G h β F0 (a0 + 2) (a0 + 2) K N)) (ratR.neg (cc G h β F0 (a0 + 2) (a0 + 2 + st) K N))) := by
  obtain ⟨a, ea⟩ : ∃ a : Nat, a = a0 + 2 := ⟨_, rfl⟩
  rw [← ea]
  intro e he
  have small : ∃ e', qpos e' ∧ ratO.le e' e ∧ ratO.le e' ratR.one := by
    cases ratO.le_total e ratR.one with
    | inl g => exact ⟨e, he, ratO.le_refl e, g⟩
    | inr g => exact ⟨ratR.one, ⟨LibOF.nn_one ratR ratPos, HaarGenS.one_ne⟩, g, ratO.le_refl _⟩
  obtain ⟨e', he', hle, hle1⟩ := small
  obtain ⟨K0, hK0⟩ := loc_gap G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc a0 st r hr hr1 hur e' he' hle1
  refine ⟨K0 + (a + st), fun K hK => ?_⟩
  obtain ⟨b, s, eb, es, g⟩ := hK0 K (Nat.le_trans (Nat.le_add_right _ _) hK)
  rw [← ea] at eb g
  have m2 : a + st < K + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hK)
  have m1 : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a st) m2
  have es' : a + st + s + 1 = 2 * K + 2 := by
    rw [← eb, ← es]
    lib_nat
  rw [FamObs.O_lo G.N K _ a m1, FamObs.O_hi G.N K _ a b m1 eb, FamObs.O_hi G.N K _ (a + st) s m2 es'] at g
  intro t ht
  obtain ⟨N0, hN0⟩ := g t ht
  refine ⟨N0, fun N hNN => ?_⟩
  have q' : ratO.le (ratR.neg t) (ratR.add (ratR.add (ratR.mul r (cc G h β F0 a a K N)) e')
      (ratR.neg (cc G h β F0 a (a + st) K N))) := hN0 N hNN
  show ratO.le (ratR.neg t) (ratR.add (ratR.add (ratR.mul r (cc G h β F0 a a K N)) (ratR.neg (cc G h β F0 a (a + st) K N))) e)
  exact leo _ _ _ (TMZ.nn_add ratR ratO _ _ (sbo q') (sbo hle)) (by lib_ring)

include hh in
/-- the reflection form as a statement along the boxes -/
theorem ln_form (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x0 y0 : Q) (sm : Sm β mf κf ms κs u x0 y0)
    (w m : Nat) (Lk : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m Lk F0) (a k : Nat) (x y : Q) :
    LN (fun K N => ApproxCS.qf x y (cc G h β F0 a a K N) (cc G h β F0 a (a + k) K N) (cc G h β F0 (a + k) (a + k) K N)) :=
  ln_of _ (w + (a + k + (m + 1))) (fun K hK => form_box G h hh hgrp hOX hN hB β mf κf ms κs u x0 y0 sm w m Lk F0 lc a k K
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hK) (Nat.le_succ K))
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hK)) x y)

include hh in
/-- **c(2, 2) ≤ ρ² c(1, 1)** -/
theorem ln_c22 (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0)
    (ρ : Q) (hρ : qpos ρ) (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) :
    LN (fun K N => ratR.add (ratR.mul (pwR ratR ρ 2) (cc G h β F0 1 1 K N)) (ratR.neg (cc G h β F0 2 2 K N))) := by
  have p0 : qpos (pwR ratR ρ 2) := ⟨nn0 (GapWilsonLim.pw_nnG ratR ratO one_nn ρ (le0 hρ.1) 2),
    GapVolE.pw_ne ratR ratO ρ (le0 hρ.1) hρ.2 IntBox.one_nn' HaarGenS.one_ne 2⟩
  have g := ln_gap2 G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc 0 2 (pwR ratR ρ 2) (le0 p0.1)
    (GapWilsonLim.pw_le1 ratR ratO one_nn ρ (le0 hρ.1) hρ1 2) (FamLim.hur_pow u ρ (sm.sc 0).hu0 huρ 2)
  have f := ln_form G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m _ F0 lc 1 2 (pwR ratR ρ 2) (ratR.neg ratR.one)
  have s := ln_scale (ratOF.inv (pwR ratR ρ 2)) (le0 (LibOF.nn_inv ratR ratPos ratOF _ p0.1 p0.2)) _ (ln_add _ _ f g)
  have i := ratOF.mul_inv _ p0.2
  refine ln_ext _ _ (w + (m + 6)) (fun K hK N => ?_) s
  have hw : w ≤ K + 1 := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hK) (Nat.le_succ K)
  have hm : m + 6 ≤ K := Nat.le_trans (Nat.le_add_left _ _) hK
  have t1 := cc_shift G h hh hgrp hOX hB β w m _ F0 lc 1 2 1 K N hw (Nat.lt_succ_of_le (Nat.le_trans (Nat.le.intro (show m + 2 + 1 + 1 + 2 = m + 6 from rfl)) hm))
  have t2 := cc_shift G h hh hgrp hOX hB β w m _ F0 lc 2 3 1 K N hw (Nat.lt_succ_of_le (Nat.le_trans (Nat.le.intro (show m + 3 + 1 + 1 + 1 = m + 6 from rfl)) hm))
  have t1' : cc G h β F0 1 (1 + 2) K N = cc G h β F0 2 2 K N := t1
  have t2' : cc G h β F0 (0 + 2) (0 + 2 + 2) K N = cc G h β F0 (1 + 2) (1 + 2) K N := t2
  have t3 : cc G h β F0 (0 + 2) (0 + 2) K N = cc G h β F0 2 2 K N := rfl
  show ratR.mul _ (ratR.add (ApproxCS.qf _ _ _ _ _) (ratR.add (ratR.mul _ _) (ratR.neg _))) = _
  rw [t1', t2', t3]
  generalize cc G h β F0 1 1 K N = c11
  generalize cc G h β F0 2 2 K N = c22
  generalize cc G h β F0 (1 + 2) (1 + 2) K N = c33
  generalize pwR ratR ρ 2 = p at i ⊢
  generalize ratOF.inv p = j at i ⊢
  unfold ApproxCS.qf
  have e : ratR.mul j (ratR.add (ratR.add (ratR.add (ratR.mul (ratR.mul p p) c11) (ratR.mul (ratR.mul p (ratR.neg ratR.one)) (ratR.add c22 c22)))
      (ratR.mul (ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one)) c33)) (ratR.add (ratR.mul p c22) (ratR.neg c33))) =
      ratR.mul (ratR.mul p j) (ratR.add (ratR.mul p c11) (ratR.neg c22)) := by lib_ring
  rw [e, i]
  lib_ring

include hh in
/-- **c(1, 1 + t) ≤ ρ^t c(1, 1)** -/
theorem ln_gap1 (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0)
    (ρ : Q) (hρ : qpos ρ) (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) (t : Nat) :
    LN (fun K N => ratR.add (ratR.mul (pwR ratR ρ t) (cc G h β F0 1 1 K N)) (ratR.neg (cc G h β F0 1 (1 + t) K N))) := by
  cases t with
  | zero =>
    refine ln_of _ 0 (fun K _ e he => ⟨0, fun N _ => ?_⟩)
    show ratO.le (ratR.neg e) (ratR.add (ratR.mul ratR.one (cc G h β F0 1 1 K N)) (ratR.neg (cc G h β F0 1 1 K N)))
    exact leo _ _ _ (le0 he.1) (by lib_ring)
  | succ s =>
    have pn := fun n => GapWilsonLim.pw_nnG ratR ratO one_nn ρ (le0 hρ.1) n
    have p0 : pwR ratR ρ (s + 1) ≠ ratR.zero := GapVolE.pw_ne ratR ratO ρ (le0 hρ.1) hρ.2 IntBox.one_nn' HaarGenS.one_ne (s + 1)
    have h2 : qpos (ratR.add (pwR ratR ρ (s + 1)) (pwR ratR ρ (s + 1))) := by
      have hp : qpos (pwR ratR ρ (s + 1)) := ⟨nn0 (pn _), p0⟩
      have two : ratR.add (pwR ratR ρ (s + 1)) (pwR ratR ρ (s + 1)) = ratR.mul (natR ratR 2) (pwR ratR ρ (s + 1)) := by
        show _ = ratR.mul (ratR.add (ratR.add ratR.zero ratR.one) ratR.one) (pwR ratR ρ (s + 1))
        lib_ring
      have q := ExpTail.natR_pos ratR ratO one_nn HaarGenS.one_ne 1
      rw [two]
      exact ⟨ratPos.nn_mul _ _ (nn0 q.1) hp.1, LibCRealOrd.mul_ne_zero' ratR ratPos ratOF q.2 hp.2⟩
    have g := ln_gap2 G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc 0 (s + s) (pwR ratR ρ (s + s)) (pn _)
      (GapWilsonLim.pw_le1 ratR ratO one_nn ρ (le0 hρ.1) hρ1 _) (FamLim.hur_pow u ρ (sm.sc 0).hu0 huρ _)
    have c := ln_scale (pwR ratR ρ (s + s)) (pn _) _ (ln_c22 G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc ρ hρ hρ1 huρ)
    have f := ln_form G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m _ F0 lc 1 (s + 1) (pwR ratR ρ (s + 1)) (ratR.neg ratR.one)
    have z := ln_scale (ratOF.inv (ratR.add (pwR ratR ρ (s + 1)) (pwR ratR ρ (s + 1))))
      (le0 (LibOF.nn_inv ratR ratPos ratOF _ h2.1 h2.2)) _ (ln_add _ _ f (ln_add _ _ g c))
    have i := ratOF.mul_inv _ h2.2
    refine ln_ext _ _ (w + (m + s + s + 4)) (fun K hK N => ?_) z
    have hw : w ≤ K + 1 := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hK) (Nat.le_succ K)
    have hm : m + s + s + 4 ≤ K := Nat.le_trans (Nat.le_add_left _ _) hK
    have t1 := cc_shift G h hh hgrp hOX hB β w m _ F0 lc 2 (2 + s) s K N hw
      (Nat.lt_succ_of_le (Nat.le_trans (Nat.le.intro (show m + (2 + s) + s + 1 + 1 = m + s + s + 4 by lib_nat)) hm))
    have t1' : cc G h β F0 (0 + 2) (0 + 2 + (s + s)) K N = cc G h β F0 (1 + (s + 1)) (1 + (s + 1)) K N := by
      rw [show 0 + 2 + (s + s) = 2 + s + s by lib_nat, show 1 + (s + 1) = 2 + s by lib_nat]
      exact t1
    have t3 : cc G h β F0 (0 + 2) (0 + 2) K N = cc G h β F0 2 2 K N := rfl
    show ratR.mul _ (ratR.add (ApproxCS.qf _ _ _ _ _) (ratR.add (ratR.add (ratR.mul _ _) (ratR.neg _))
      (ratR.mul _ (ratR.add (ratR.mul _ _) (ratR.neg _))))) = _
    rw [t1', t3]
    have e1 : pwR ratR ρ (s + s) = ratR.mul (pwR ratR ρ s) (pwR ratR ρ s) := FamLim.pw_addQ ρ s s
    have e2 : pwR ratR ρ (s + 1) = ratR.mul (pwR ratR ρ s) ρ := rfl
    have e3 : pwR ratR ρ 2 = ratR.mul (ratR.mul ratR.one ρ) ρ := rfl
    rw [e2] at i ⊢
    rw [e1, e3]
    generalize cc G h β F0 1 1 K N = c11
    generalize cc G h β F0 2 2 K N = c22
    generalize cc G h β F0 1 (1 + (s + 1)) K N = c1t
    generalize cc G h β F0 (1 + (s + 1)) (1 + (s + 1)) K N = ctt
    generalize pwR ratR ρ s = p at i ⊢
    generalize ratOF.inv (ratR.add (ratR.mul p ρ) (ratR.mul p ρ)) = j at i ⊢
    unfold ApproxCS.qf
    have e : ratR.mul j (ratR.add (ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.mul p ρ) (ratR.mul p ρ)) c11)
        (ratR.mul (ratR.mul (ratR.mul p ρ) (ratR.neg ratR.one)) (ratR.add c1t c1t)))
        (ratR.mul (ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one)) ctt))
        (ratR.add (ratR.add (ratR.mul (ratR.mul p p) c22) (ratR.neg ctt))
          (ratR.mul (ratR.mul p p) (ratR.add (ratR.mul (ratR.mul (ratR.mul ratR.one ρ) ρ) c11) (ratR.neg c22))))) =
        ratR.mul (ratR.mul (ratR.add (ratR.mul p ρ) (ratR.mul p ρ)) j) (ratR.add (ratR.mul (ratR.mul p ρ) c11) (ratR.neg c1t)) := by lib_ring
    rw [e, i]
    lib_ring

include hh in
/-- the gap at every time a ≥ 1 along the boxes -/
theorem ln_gap (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0)
    (ρ : Q) (hρ : qpos ρ) (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) (t : Nat) : ∀ a0 : Nat,
    LN (fun K N => ratR.add (ratR.mul (pwR ratR ρ t) (cc G h β F0 (a0 + 1) (a0 + 1) K N)) (ratR.neg (cc G h β F0 (a0 + 1) (a0 + 1 + t) K N)))
  | 0 => ln_gap1 G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc ρ hρ hρ1 huρ t
  | a0 + 1 => ln_gap2 G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc a0 t (pwR ratR ρ t)
      (GapWilsonLim.pw_nnG ratR ratO one_nn ρ (le0 hρ.1) t) (GapWilsonLim.pw_le1 ratR ratO one_nn ρ (le0 hρ.1) hρ1 t)
      (FamLim.hur_pow u ρ (sm.sc 0).hu0 huρ t)

include hh in
/-- **the gap inequality in infinite volume at every time a ≥ 1, for one local observable** -/
theorem vac_inf1 (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (hw0 : 0 < w) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0) (a0 st : Nat)
    (ρ : Q) (hρ : qpos ρ) (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) :
    RNonneg (rSub (rScale (pwR ratR ρ st) (Cvac G h hh β (w + m + (a0 + 1) + st + 2) (lo G F0 (a0 + 1)) (mir G F0 (a0 + 1)) (lo G F0 0)))
      (Cvac G h hh β (w + m + (a0 + 1) + st + 2) (lo G F0 (a0 + 1)) (mir G F0 (a0 + 1 + st)) (lo G F0 0))) := by
  obtain ⟨p0, p1, p2⟩ := pcs G h hh hgrp hOX hN w m hw0 l0 Lk0 F0 lc (a0 + 1) st (Nat.succ_pos _) _ rfl
  have hw : w ≤ w + m + (a0 + 1) + st + 2 := Nat.le.intro (show w + (m + (a0 + 1) + st + 2) = w + m + (a0 + 1) + st + 2 by lib_nat)
  have l1 : m + 0 + 1 ≤ w + m + (a0 + 1) + st + 2 :=
    Nat.le.intro (show m + 0 + 1 + (w + (a0 + 1) + st + 1) = w + m + (a0 + 1) + st + 2 by lib_nat)
  have pz := pc_lo G h hh w m (w + m + (a0 + 1) + st + 2) (w + m + (a0 + 1) + st + 2) 0 l0 Lk0 F0 hgrp hOX hN lc hw0 hw hw l1
    (Nat.le_of_lt l1)
  refine gap_box _ _ _ _ (pwR ratR ρ st) (nn0 (GapWilsonLim.pw_nnG ratR ratO one_nn ρ (le0 hρ.1) st))
    (GapWilsonLim.pw_le1 ratR ratO one_nn ρ (le0 hρ.1) hρ1 st)
    (conv_vac G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m _ F0 lc _ _ _ _ _ (Nat.succ_pos _) _ _ _ _ _ p0 p1 pz)
    (conv_vac G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m _ F0 lc _ _ _ _ _ (Nat.succ_pos _) _ _ _ _ _ p0 p2 pz)
    (fun e he => ?_)
  obtain ⟨K0, hK0⟩ := ln_gap G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc ρ hρ hρ1 huρ st a0 e he
  refine ⟨K0, fun K hK t ht => ?_⟩
  obtain ⟨N0, hN0⟩ := hK0 K hK t ht
  refine ⟨N0, fun N hN => ?_⟩
  have q : ratO.le (ratR.neg t) (ratR.add (ratR.add (ratR.mul (pwR ratR ρ st) (cc G h β F0 (a0 + 1) (a0 + 1) K N))
    (ratR.neg (cc G h β F0 (a0 + 1) (a0 + 1 + st) K N))) e) := hN0 N hN
  show ratO.le (ratR.neg t) (ratR.add (ratR.add (ratR.mul (pwR ratR ρ st) (cc G h β F0 (a0 + 1) (a0 + 1) K N)) e)
    (ratR.neg (cc G h β F0 (a0 + 1) (a0 + 1 + st) K N)))
  exact leo _ _ _ (sbo q) (by lib_ring)

end

/-- **the mass gap at strong coupling in infinite volume at every time a ≥ 1**, for finite families and every gauge group -/
theorem gap_vac1 (u ρ : Q) (hu : qpos u) (hu1 : ratO.le u ratR.one)
    (h98 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR (4 * 24 + 2))))) (hρ : qpos ρ)
    (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) :
    ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 → ∀ (G : GG) (h : MP → Q) (hh : HaarOK G h),
      IsGroup G → (∀ f, f ∈ G.all → OnlyX G.N f) → 0 < G.N → 0 < 2 * G.N * G.N →
      ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc G h hh F) →
        ∃ w m : Nat, ∀ a0 st : Nat,
          let F : Nat → MP := fun H => famF H fam
          RNonneg (rSub (rScale (pwR ratR ρ st)
              (Cvac G h hh β (w + m + (a0 + 1) + st + 2) (lo G F (a0 + 1)) (mir G F (a0 + 1)) (lo G F 0)))
            (Cvac G h hh β (w + m + (a0 + 1) + st + 2) (lo G F (a0 + 1)) (mir G F (a0 + 1 + st)) (lo G F 0))) := by
  obtain ⟨β0, hβ0, H⟩ := StrongC.strong_ex u hu hu1 h98
  refine ⟨β0, hβ0, fun β hβ hββ G h hh hgrp hOX hN hB fam hfam => ?_⟩
  obtain ⟨mf, κf, ms, κs, x, y, sm⟩ := H β hβ hββ
  obtain ⟨a, w, m, l0, Lk0, ha, hw, lc⟩ := il_norm G h hh _ (il_fam G h hh fam hfam)
  refine ⟨w, m, fun a0 st => ?_⟩
  have g := vac_inf1 G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m hw l0 Lk0 _ lc a0 st ρ hρ hρ1 huρ
  refine rnn_unscale (ratR.mul a a) ⟨ratPos.nn_mul _ _ ha.1 ha.1, LibCRealOrd.mul_ne_zero' ratR ratPos ratOF ha.2 ha.2⟩ _ _
    (fun n => ?_) g
  have c1 := cvac_smul G h hh β (w + m + (a0 + 1) + st + 2) a _ _ _ _ _ _ (lo_smul G a (fun H => famF H fam) (a0 + 1))
    (mir_smul G a (fun H => famF H fam) (a0 + 1)) (lo_smul G a (fun H => famF H fam) 0) n
  have c2 := cvac_smul G h hh β (w + m + (a0 + 1) + st + 2) a _ _ _ _ _ _ (lo_smul G a (fun H => famF H fam) (a0 + 1))
    (mir_smul G a (fun H => famF H fam) (a0 + 1 + st)) (lo_smul G a (fun H => famF H fam) 0) n
  show ratR.add (ratR.mul (pwR ratR ρ st) (Cvac G h hh β (w + m + (a0 + 1) + st + 2)
      (lo G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 1)) (mir G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 1))
      (lo G (fun H => mpMul (mpC a) (famF H fam)) 0) n))
      (ratR.neg (Cvac G h hh β (w + m + (a0 + 1) + st + 2)
        (lo G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 1)) (mir G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 1 + st))
        (lo G (fun H => mpMul (mpC a) (famF H fam)) 0) n)) =
    ratR.mul (ratR.mul a a) (ratR.add (ratR.mul (pwR ratR ρ st) (Cvac G h hh β (w + m + (a0 + 1) + st + 2)
      (lo G (fun H => famF H fam) (a0 + 1)) (mir G (fun H => famF H fam) (a0 + 1)) (lo G (fun H => famF H fam) 0) n))
      (ratR.neg (Cvac G h hh β (w + m + (a0 + 1) + st + 2)
        (lo G (fun H => famF H fam) (a0 + 1)) (mir G (fun H => famF H fam) (a0 + 1 + st)) (lo G (fun H => famF H fam) 0) n)))
  rw [c1, c2]
  generalize Cvac G h hh β (w + m + (a0 + 1) + st + 2) (lo G (fun H => famF H fam) (a0 + 1)) (mir G (fun H => famF H fam) (a0 + 1))
    (lo G (fun H => famF H fam) 0) n = p
  generalize Cvac G h hh β (w + m + (a0 + 1) + st + 2) (lo G (fun H => famF H fam) (a0 + 1))
    (mir G (fun H => famF H fam) (a0 + 1 + st)) (lo G (fun H => famF H fam) 0) n = q
  generalize pwR ratR ρ st = r
  lib_ring

/-- **the statement of ym/StrongGap with every time a ≥ 1** (there a ≥ 2) -/
def StrongGap1 : Prop :=
  ∃ β0, qpos β0 ∧ ∀ G : GG, IsGaugeGrp G → (∀ f, f ∈ G.all → OnlyX G.N f) → ∀ (h : MP → Q) (hh : HaarOK G h) (β : Q),
    ratO.le ratR.zero β → ratO.le β β0 →
    ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc G h hh F) →
      ∃ w m : Nat, ∀ a0 t : Nat,
        let F : Nat → MP := fun H => famF H fam
        RNonneg (rSub (rScale (pwR ratR StrongGap.r3 t)
            (Cvac G h hh β (w + m + (a0 + 1) + t + 2) (lo G F (a0 + 1)) (mir G F (a0 + 1)) (lo G F 0)))
          (Cvac G h hh β (w + m + (a0 + 1) + t + 2) (lo G F (a0 + 1)) (mir G F (a0 + 1 + t)) (lo G F 0)))

theorem strong_gap1_holds : StrongGap1 := by
  have r3p : qpos StrongGap.r3 := ⟨nn0 (GapWilsonLim.pw_nnG ratR ratO one_nn _ hq_nn 3), fun e => StrongGap.w7_pos.2 (by
    have l := StrongGap.w7_r3
    rw [e, show ratR.mul ratR.zero ratR.zero = ratR.zero by lib_ring] at l
    exact ratO.le_antisymm _ _ l StrongGap.w7_nn)⟩
  obtain ⟨β0, hβ0, H⟩ := gap_vac1 StrongGap.w7 StrongGap.r3 StrongGap.w7_pos
    (GapWilsonLim.pw_le1 ratR ratO one_nn _ hq_nn StrongGap.hq_le1 7) StrongGap.h98_w7 r3p
    (GapWilsonLim.pw_le1 ratR ratO one_nn _ hq_nn StrongGap.hq_le1 3) StrongGap.w7_r3
  refine ⟨β0, hβ0, fun G hG hOX h hh β hβ hββ fam hfam => ?_⟩
  exact H β hβ hββ G h hh hG.grp hOX hG.pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hG.pos) hG.pos) fam hfam

end TimeOne

#print axioms TimeOne.ln_of
#print axioms TimeOne.ln_ext
#print axioms TimeOne.ln_add
#print axioms TimeOne.ln_scale
#print axioms TimeOne.ln_gap2
#print axioms TimeOne.ln_form
#print axioms TimeOne.ln_c22
#print axioms TimeOne.ln_gap1
#print axioms TimeOne.ln_gap
#print axioms TimeOne.vac_inf1
#print axioms TimeOne.gap_vac1
#print axioms TimeOne.strong_gap1_holds
