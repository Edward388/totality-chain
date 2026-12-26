/-
  ym/RatLow — T45, CL1-b3, step 4a: the ratio that defines the box coupling t_k from below, at a fixed box.  The signs of the doubly
  and the singly twisted box differ on the stack x_0 = x_3 = 0 of the plane (0,3) only, 4^k plaquettes, so the two actions differ by
  at most 2·4^k at every configuration.
    MM_val      the total sign difference is 2 · 2^k · 2^k
    dif_pt      S_one ≤ S_two + 2·4^k at every configuration of unit quaternions
    one_two     Z_one(β) ≤ e_N(2·4^k β) Z_two(β) + 2 T
    ratS_low    **1 − 2 T ≤ e_N(2·4^k β) ratS(β)**
  T = TT(4βP) of ym/RpLim tends to 0.  With ym/RatUp.ratS_up, −log ratS(β) is of the size of β from both sides at a fixed box.  The
  constant 2·4^k is not uniform in k.  Lean 4 core only, no axioms.
-/
import ym.RatUp
import ym.TwPoin

namespace RatLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos UnitAct BgPlaq OneLow
open SphPos hiding nP
open RadMom (ab)
open LinkGauge (plqS)
open TwistGap SheetSum RectStokes PlaqW TwistBox RpPlaq RpTwist BoxFlux RpLim TwoUp RatUp
open SU2Char (cN)

/-! ## sums over the plaquettes of the box -/

theorem SS_le (k : Nat) (f g : St → Nat × Nat → Q) (h : ∀ z p, InB k z → p ∈ pls → ratO.le (f z p) (g z p)) : ratO.le (SS k f) (SS k g) := by
  unfold SS
  exact sl_le _ _ _ (fun z hz => sl_le _ _ _ (fun p hp => h z p (sts_in k z hz) hp))

theorem SS_zero (k : Nat) : SS k (fun _ _ => ratR.zero) = ratR.zero := by
  unfold SS
  exact (sl_ext _ _ _ (fun _ _ => sl_zero _)).trans (sl_zero _)

theorem SS_nn (k : Nat) (f : St → Nat × Nat → Q) (h : ∀ z p, InB k z → p ∈ pls → ratO.le ratR.zero (f z p)) : ratO.le ratR.zero (SS k f) :=
  ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (SS_zero k).symm) (SS_le k _ _ h)

/-- a sum of terms of size at most 1 -/
theorem SS_ab (k : Nat) (f : St → Nat × Nat → Q) (h : ∀ z p, InB k z → p ∈ pls → ab ratR ratO (f z p) ratR.one) : ab ratR ratO (SS k f) (nP k) := by
  refine ⟨SS_le k _ _ (fun z p hz hp => (h z p hz hp).1), ?_⟩
  have a := SS_nn k (fun z p => ratR.add ratR.one (f z p)) (fun z p hz hp => one_add _ (h z p hz hp))
  rw [SS_add k (fun _ _ => ratR.one) f] at a
  change ratO.le _ (ratR.add (nP k) (SS k f)) at a
  exact UVRec.of_cert ratR ratO _ _ _ a (by lib_ring)

/-! ## the sign difference -/

/-- the difference of the signs: 2 on the stack of the plane (0,3), 0 elsewhere -/
def hh (z : St) (p : Nat × Nat) : Q := ratR.add (sg F1 z p) (ratR.neg (sg FF z p))

def two : Q := ratR.add ratR.one ratR.one

theorem hh_val (z : St) (p : Nat × Nat) (hp : p ∈ pls) : hh z p = ratR.zero ∨ hh z p = two := by
  refine pls_all (fun p => hh z p = ratR.zero ∨ hh z p = two) ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · exact Or.inl (show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero by lib_ring)
  · exact Or.inl (show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero by lib_ring)
  · show ratR.add ratR.one (ratR.neg (cond (Nat.beq z.1 0 && Nat.beq z.2.2.2 0) (ratR.neg ratR.one) ratR.one)) = ratR.zero ∨
      ratR.add ratR.one (ratR.neg (cond (Nat.beq z.1 0 && Nat.beq z.2.2.2 0) (ratR.neg ratR.one) ratR.one)) = two
    cases (Nat.beq z.1 0 && Nat.beq z.2.2.2 0) with
    | false => exact Or.inl (show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero by lib_ring)
    | true => exact Or.inr (show ratR.add ratR.one (ratR.neg (ratR.neg ratR.one)) = ratR.add ratR.one ratR.one by lib_ring)
  · refine Or.inl ?_
    show ratR.add (cond (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0) (ratR.neg ratR.one) ratR.one) (ratR.neg (cond (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0) (ratR.neg ratR.one) ratR.one)) = ratR.zero
    generalize cond (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0) (ratR.neg ratR.one) ratR.one = x
    lib_ring
  · exact Or.inl (show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero by lib_ring)
  · exact Or.inl (show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero by lib_ring)

theorem two_nn : ratO.le ratR.zero two := UVRec.nn_add ratR ratO _ _ one_nn one_nn

theorem hh_nn (z : St) (p : Nat × Nat) (hp : p ∈ pls) : ratO.le ratR.zero (hh z p) := by
  cases hh_val z p hp with
  | inl h => rw [h]; exact ratO.le_refl _
  | inr h => rw [h]; exact two_nn

theorem hh_le (z : St) (p : Nat × Nat) (hp : p ∈ pls) : ratO.le (hh z p) two := by
  cases hh_val z p hp with
  | inl h => rw [h]; exact two_nn
  | inr h => rw [h]; exact ratO.le_refl _

/-- the total sign difference -/
def MM (k : Nat) : Q := SS k hh

theorem MM_nn (k : Nat) : ratO.le ratR.zero (MM k) := SS_nn k _ (fun z p _ hp => hh_nn z p hp)

theorem MM_le (k : Nat) : ratO.le (MM k) (ratR.add (nP k) (nP k)) :=
  ratO.le_trans _ _ _ (SS_le k hh (fun _ _ => ratR.add ratR.one ratR.one) (fun z p _ hp => hh_le z p hp))
    (R2aAbs.leq ratR ratO _ _ (SS_add k (fun _ _ => ratR.one) (fun _ _ => ratR.one)))

theorem hh_pls (z : St) : sl (fun p => hh z p) pls = cond (Nat.beq z.1 0) (cond (Nat.beq z.2.2.2 0) two ratR.zero) ratR.zero := by
  show ratR.add (ratR.add ratR.one (ratR.neg ratR.one)) (ratR.add (ratR.add ratR.one (ratR.neg ratR.one))
    (ratR.add (ratR.add ratR.one (ratR.neg (cond (Nat.beq z.1 0 && Nat.beq z.2.2.2 0) (ratR.neg ratR.one) ratR.one)))
    (ratR.add (ratR.add (cond (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0) (ratR.neg ratR.one) ratR.one) (ratR.neg (cond (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0) (ratR.neg ratR.one) ratR.one)))
    (ratR.add (ratR.add ratR.one (ratR.neg ratR.one)) (ratR.add (ratR.add ratR.one (ratR.neg ratR.one)) ratR.zero))))) = _
  generalize cond (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0) (ratR.neg ratR.one) ratR.one = x
  unfold two
  cases Nat.beq z.1 0 <;> cases Nat.beq z.2.2.2 0 <;> dsimp only [cond, and] <;> lib_ring

/-- one site of a circle -/
theorem sl_pt (a : Q) : ∀ n, sl (fun x => cond (Nat.beq x 0) a ratR.zero) (rg (n + 1)) = a
  | 0 => by
    show ratR.add a ratR.zero = a
    lib_ring
  | n + 1 => by
    show ratR.add ratR.zero (sl (fun x => cond (Nat.beq x 0) a ratR.zero) (rg (n + 1))) = a
    rw [sl_pt a n]
    lib_ring

theorem pw_suc : ∀ k, ∃ n, 2 ^ k = n + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨n, e⟩ := pw_suc k
    refine ⟨2 * n + 1, ?_⟩
    show 2 ^ k * 2 = 2 * n + 1 + 1
    rw [e]
    lib_nat

theorem sl_pw (a : Q) (k : Nat) : sl (fun x => cond (Nat.beq x 0) a ratR.zero) (rg (2 ^ k)) = a := by
  obtain ⟨n, e⟩ := pw_suc k
  rw [e]
  exact sl_pt a n

/-- **the total sign difference** -/
theorem MM_val (k : Nat) : MM k = ratR.mul (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) two := by
  unfold MM SS
  rw [sl_ext _ _ _ (fun z _ => hh_pls z), TwPoin.sl_sts]
  have e : ∀ a : Nat, sl (fun _b : Nat => sl (fun _c : Nat => sl (fun d => cond (Nat.beq a 0) (cond (Nat.beq d 0) two ratR.zero) ratR.zero) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k)) =
      cond (Nat.beq a 0) (ratR.mul (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) two) ratR.zero := fun a => by
    rw [sl_con, sl_con]
    cases Nat.beq a 0 with
    | false =>
      show ratR.mul _ (ratR.mul _ (sl (fun _ => ratR.zero) (rg (2 ^ (k + 1))))) = ratR.zero
      rw [sl_zero]
      lib_ring
    | true =>
      show ratR.mul _ (ratR.mul _ (sl (fun d => cond (Nat.beq d 0) two ratR.zero) (rg (2 ^ (k + 1))))) = ratR.mul (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) two
      rw [sl_pw]
      lib_ring
  exact (sl_ext _ _ _ (fun a _ => e a)).trans (sl_pw _ k)

/-! ## one configuration -/

section
variable (k : Nat) (c : List (Nat → Q)) (hl : c.length = nL k) (h : UC c)

include hl h in
theorem wv_ab (z : St) (p : Nat × Nat) (hz : InB k z) (hp : p ∈ pls) : ab ratR ratO (Wv SU2.N k (valOf 8 c) z p) ratR.one := by
  have h4 := pls_lt p hp
  have e : Wv SU2.N k (valOf 8 c) z p = _ := wv_lq c h (idx k z p.1) (idx k (up k z p.1) p.2) (idx k (up k z p.2) p.1) (idx k z p.2)
    (by rw [hl]; exact idx_lt k _ _ hz h4.1) (by rw [hl]; exact idx_lt k _ _ (up_in k z hz _) h4.2)
    (by rw [hl]; exact idx_lt k _ _ (up_in k z hz _) h4.1) (by rw [hl]; exact idx_lt k _ _ hz h4.2)
  rw [e]
  have u := fun b => lq_un c b h
  exact un_ab _ (un_mul ratR _ _ (un_mul ratR _ _ (un_mul ratR _ _ (u _) (u _)) (by rw [qn_qc, u])) (by rw [qn_qc, u]))

theorem sgn_ab (b : Bool) (w : Q) (hw : ab ratR ratO w ratR.one) : ab ratR ratO (ratR.mul (sgn b) w) ratR.one := by
  cases b with
  | false =>
    rw [show ratR.mul (sgn false) w = w from (show ratR.mul ratR.one w = w by lib_ring)]
    exact hw
  | true =>
    rw [show ratR.mul (sgn true) w = ratR.neg w from (show ratR.mul (ratR.neg ratR.one) w = ratR.neg w by lib_ring)]
    exact ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hw.2) (by lib_ring), UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hw.1) (by lib_ring)⟩

include hl h in
theorem s1_ab : ab ratR ratO (S1 k c) (nP k) := SS_ab k _ (fun z p hz hp => sgn_ab _ _ (wv_ab k c hl h z p hz hp))

include hl h in
theorem s2_ab : ab ratR ratO (Sg k c) (nP k) := SS_ab k _ (fun z p hz hp => sgn_ab _ _ (wv_ab k c hl h z p hz hp))

include hl h in
/-- **the two actions at one configuration** -/
theorem dif_pt : ratO.le (S1 k c) (ratR.add (Sg k c) (MM k)) := by
  unfold MM
  have e : ratR.add (Sg k c) (SS k hh) = SS k (fun z p => ratR.add (ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 c) z p)) (hh z p)) := (SS_add k _ _).symm
  rw [e]
  refine SS_le k _ _ (fun z p hz hp => ?_)
  have w := ratO.mul_nonneg _ _ (hh_nn z p hp) (UVRec.to_sub ratR ratO _ _ (wv_ab k c hl h z p hz hp).1)
  refine UVRec.of_cert ratR ratO _ _ _ w ?_
  unfold hh
  generalize sg FF z p = s
  generalize sg F1 z p = t
  generalize Wv SU2.N k (valOf 8 c) z p = x
  lib_ring

end

/-- the size used for the truncation error -/
def bL (k : Nat) (β : Q) : Q := ratR.mul β (ratR.add (ratR.add (nP k) (nP k)) (ratR.add (nP k) (nP k)))

theorem bL_nn (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) : ratO.le ratR.zero (bL k β) :=
  ratO.mul_nonneg _ _ hβ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (nP_nn k) (nP_nn k)) (UVRec.nn_add ratR ratO _ _ (nP_nn k) (nP_nn k)))

/-- |x| ≤ b from |x'| ≤ b' and β ≥ 0 -/
theorem ab_mul (β x b : Q) (hβ : ratO.le ratR.zero β) (h : ab ratR ratO x b) : ab ratR ratO (ratR.mul β x) (ratR.mul β b) :=
  ⟨UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hβ (UVRec.to_sub ratR ratO _ _ h.1)) (by lib_ring),
    UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hβ (UVRec.to_sub ratR ratO _ _ h.2)) (by lib_ring)⟩

/-- **the comparison at one configuration** -/
theorem low_pt (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (c : List (Nat → Q)) (hl : c.length = nL k) (h : UC c) (m : Nat) :
    ratO.le (ee (2 * m + 2) (ratR.mul β (S1 k c)))
      (ratR.add (ratR.mul (ee (2 * m + 2) (ratR.mul β (MM k))) (ee (2 * m + 2) (ratR.mul β (Sg k c)))) (ratR.add (TT (bL k β) (2 * m + 2)) (TT (bL k β) (2 * m + 2)))) := by
  have a := s1_ab k c hl h
  have b := s2_ab k c hl h
  have d := UVRec.to_sub ratR ratO _ _ (dif_pt k c hl h)
  have M0 := MM_nn k
  have M2 := UVRec.to_sub ratR ratO _ _ (MM_le k)
  have P0 := nP_nn k
  have a1 := UVRec.to_sub ratR ratO _ _ a.1
  have a2 := UVRec.to_sub ratR ratO _ _ a.2
  have b1 := UVRec.to_sub ratR ratO _ _ b.1
  have b2 := UVRec.to_sub ratR ratO _ _ b.2
  have P3 := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ P0 P0) P0
  have xa : ab ratR ratO (ratR.mul β (S1 k c)) (bL k β) := ab_mul β _ _ hβ
    ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a1 P3) (by lib_ring), UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a2 P3) (by lib_ring)⟩
  have xb : ab ratR ratO (ratR.mul β (Sg k c)) (bL k β) := ab_mul β _ _ hβ
    ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ b1 P3) (by lib_ring), UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ b2 P3) (by lib_ring)⟩
  have xm : ab ratR ratO (ratR.mul β (MM k)) (bL k β) := ab_mul β _ _ hβ
    ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ M2 (UVRec.nn_add ratR ratO _ _ P0 P0)) (by lib_ring),
      UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ M0 (UVRec.nn_add ratR ratO _ _ P3 P0)) (by lib_ring)⟩
  have xd : ab ratR ratO (ratR.mul β (ratR.add (ratR.add (Sg k c) (MM k)) (ratR.neg (S1 k c)))) (bL k β) := ab_mul β _ _ hβ
    ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ M2 (UVRec.nn_add ratR ratO _ _ b1 a2)) (by lib_ring),
      UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ d (UVRec.nn_add ratR ratO _ _ P3 P0)) (by lib_ring)⟩
  have p1 := (sp (bL k β) _ _ xa xd (2 * m + 2)).1
  have p2 := (sp (bL k β) _ _ xm xb (2 * m + 2)).2
  rw [show ratR.add (ratR.mul β (S1 k c)) (ratR.mul β (ratR.add (ratR.add (Sg k c) (MM k)) (ratR.neg (S1 k c)))) = ratR.add (ratR.mul β (MM k)) (ratR.mul β (Sg k c)) from by lib_ring] at p1
  have g := UVRec.to_sub ratR ratO _ _ (ee_one (2 * m + 2) _ (ratO.mul_nonneg _ _ hβ d))
  have n := ratO.mul_nonneg _ _ (ev_nn (ratR.mul β (S1 k c)) m) g
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ n (UVRec.to_sub ratR ratO _ _ p1)) (UVRec.to_sub ratR ratO _ _ p2)) (by lib_ring)

/-- **the singly twisted partition function against the doubly twisted one** -/
theorem one_two (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (m : Nat) :
    ratO.le (zt SU2 haarSU2 (sg F1) k β (2 * m + 2))
      (ratR.add (ratR.mul (ee (2 * m + 2) (ratR.mul β (MM k))) (zt SU2 haarSU2 (sg FF) k β (2 * m + 2))) (ratR.add (TT (bL k β) (2 * m + 2)) (TT (bL k β) (2 * m + 2)))) := by
  have a := int_mono (nL k) (Ep (YL SU2.N β (plqS (sg F1) k)) (2 * m + 2))
    (mpAdd (mpScale (ee (2 * m + 2) (ratR.mul β (MM k))) [] (Ep (YL SU2.N β (plqS (sg FF) k)) (2 * m + 2)))
      (mpScale (ratR.add (TT (bL k β) (2 * m + 2)) (TT (bL k β) (2 * m + 2))) [] (mpC oneQ))) (fun c hc hu => by
    rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, HaarGenE.evC_scale0 SU2, ev_w1, ev_wt, show evC SU2.N (mpC oneQ) c = ratR.one from evP_C _ _]
    refine ratO.le_trans _ _ _ (low_pt k β hβ c hc hu m) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize TT (bL k β) (2 * m + 2) = T
    lib_ring)
  rw [HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale, HaarGenE.integN_one SU2 haarSU2 HaarOKSU2.haar_ok] at a
  refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add (ratR.mul _ (zt SU2 haarSU2 (sg FF) k β (2 * m + 2))) (ratR.mul (ratR.add (TT (bL k β) (2 * m + 2)) (TT (bL k β) (2 * m + 2))) ratR.one) = _
  generalize TT (bL k β) (2 * m + 2) = T
  lib_ring

/-- **the ratio from below at a fixed box** -/
theorem ratS_low (i : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (m : Nat) :
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.add (TT (bL (i + 1) β) (2 * m + 2)) (TT (bL (i + 1) β) (2 * m + 2)))))
      (ratR.mul (ee (2 * m + 2) (ratR.mul β (ratR.mul (ratR.mul (cN ratR (2 ^ (i + 1))) (cN ratR (2 ^ (i + 1)))) two))) (TwistRat.ratS (i + 1) β (2 * m + 2))) := by
  have a := one_two (i + 1) β hβ m
  have e : ratR.mul (TwistRat.ratS (i + 1) β (2 * m + 2)) (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) = zt SU2 haarSU2 (sg FF) (i + 1) β (2 * m + 2) :=
    TwistRat.ratS_mul (i + 1) β m
  have z : ratO.le ratR.one (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) := TwistRat.zt_low i β (sg F1) m
  have zp : YMChain.Pos ratR ratO (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) := ⟨ratO.le_trans _ _ _ one_nn z, fun h => HaarGenS.one_ne (ratO.le_antisymm _ _ (by rw [h] at z; exact z) one_nn)⟩
  have t := tt_nn (bL (i + 1) β) (bL_nn (i + 1) β hβ) (2 * m + 2)
  rw [← e] at a
  rw [← MM_val]
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ zp ?_
  have n := UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ t t) (UVRec.to_sub ratR ratO _ _ z))
  refine ratO.le_trans _ _ _ n (R2aAbs.leq ratR ratO _ _ ?_)
  generalize zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2) = w
  generalize TwistRat.ratS (i + 1) β (2 * m + 2) = r
  generalize ee (2 * m + 2) (ratR.mul β (MM (i + 1))) = E
  generalize TT (bL (i + 1) β) (2 * m + 2) = T
  lib_ring

end RatLow

#print axioms RatLow.MM_val
#print axioms RatLow.dif_pt
#print axioms RatLow.low_pt
#print axioms RatLow.one_two
#print axioms RatLow.ratS_low
