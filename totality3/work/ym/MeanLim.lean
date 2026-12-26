/-
  ym/MeanLim — T45, CL3, the mean of a plaquette, step 2: after a closed box the mean converges as all sides are doubled.
    lone       one doubling of a side takes losses 1 + e, e ≤ 1/20, to losses 1 + 2.2 e
    cyc_mean   box with all sides 2^(i+4) and losses 1 + e, e ≤ 1/100: the means of a plaquette of any plane in this box and in the box
               with all sides doubled differ by at most 37.4 e
    mean_lim   **from a closed box: the means after j and after j + k doublings of all sides differ by at most 107 ep j, for all k**;
               64.83 ep j = 0.6483^(2^j) (ym/ExpLoss), so the difference is at most 1.66 · 0.6483^(2^j)
    mean_ls    the same from the condition of ym/ClosedOne on one box;  mean_small: for small β, no further hypothesis
  The coupling is arbitrary and no constant depends on the volume.  That some box closes is a hypothesis (OneCell), proved for small β only.
  The comparisons are those of the limits of the truncation.  Lean 4 core only, no axioms.
-/
import ym.MeanStep

namespace MeanLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing StepAct TrFlux LimLe GSeq BoxIter
open TwistBox (St pls sg)
open YMChain (Pos)
open PlaqMean (qp)
open BoxDbl (b2)
open ClosedStep (le_cg sd F0)
open SideLim (dd)
open FluxSwap (PF wA wB)
open ClosedCyc (l le_dec Start)
open LossFall (Ls)
open ExpLoss (Lz o1 lnn n1 n2 lstep lweak ex_a ex_b ep ep_nn ep_le exp_loss)
open InsSwap (O q01 q12 q23)
open GBox (InS w01 w12 w23)
open WedgeConv (Mj)
open MeanStep

/-! ## exchanges of the sides -/

theorem me_cg {a A c B a' A' c' B' : Sq} {e : Q} (h1 : ∀ m, a m = a' m) (h2 : ∀ m, A m = A' m) (h3 : ∀ m, c m = c' m) (h4 : ∀ m, B m = B' m) (h : Me a' A' c' B' e) : Me a A c B e :=
  ⟨le_cg _ _ _ _ (fun m => by rw [h1, h4]) (fun m => by rw [h2, h3, h4]) h.up, le_cg _ _ _ _ (fun m => by rw [h2, h3]) (fun m => by rw [h1, h2, h4]) h.lo⟩

theorem mb01 (g e : Q) (s s' : St) (hs : InS s O) (hs' : InS s' O) (h : MB g (w01 s) (w01 s') e) : MB g s s' e := fun p hp =>
  me_cg (q01 s (sg F0) (b2 g) O hs p hp) (zn01 s (sg F0) (b2 g)) (q01 s' (sg F0) (b2 g) O hs' p hp) (zn01 s' (sg F0) (b2 g)) (h _ (InsSwap.m01 p hp))

theorem mb12 (g e : Q) (s s' : St) (hs : InS s O) (hs' : InS s' O) (h : MB g (w12 s) (w12 s') e) : MB g s s' e := fun p hp =>
  me_cg (q12 s (sg F0) (b2 g) O hs p hp) (zn12 s (sg F0) (b2 g)) (q12 s' (sg F0) (b2 g) O hs' p hp) (zn12 s' (sg F0) (b2 g)) (h _ (InsSwap.m12 p hp))

theorem mb23 (g e : Q) (s s' : St) (hs : InS s O) (hs' : InS s' O) (h : MB g (w23 s) (w23 s') e) : MB g s s' e := fun p hp =>
  me_cg (q23 s (sg F0) (b2 g) O hs p hp) (zn23 s (sg F0) (b2 g)) (q23 s' (sg F0) (b2 g) O hs' p hp) (zn23 s' (sg F0) (b2 g)) (h _ (InsSwap.m23 p hp))

/-- all sides positive -/
theorem i0 (a b d t : Nat) : InS (sd a, sd b, sd d, sd t) O := ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _⟩

theorem mbA (g e : Q) (a b d t a' b' d' t' : Nat) (h : MB g (sd b, sd a, sd t, sd d) (sd b', sd a', sd t', sd d') e) : MB g (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e :=
  mb01 g e _ _ (i0 a b d t) (i0 a' b' d' t') (mb23 g e _ _ (i0 b a d t) (i0 b' a' d' t') h)

theorem mbB (g e : Q) (a b d t a' b' d' t' : Nat) (h : MB g (sd d, sd t, sd a, sd b) (sd d', sd t', sd a', sd b') e) : MB g (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e :=
  mb12 g e _ _ (i0 a b d t) (i0 a' b' d' t') (mb01 g e _ _ (i0 a d b t) (i0 a' d' b' t') (mb23 g e _ _ (i0 d a b t) (i0 d' a' b' t')
    (mb12 g e _ _ (i0 d a t b) (i0 d' a' t' b') h)))

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

theorem mb_tr (a b d t a' b' d' t' a2 b2' d2 t2 : Nat) (e f : Q) (h : MB g (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e)
    (k : MB g (sd a', sd b', sd d', sd t') (sd a2, sd b2', sd d2, sd t2) f) : MB g (sd a, sd b, sd d, sd t) (sd a2, sd b2', sd d2, sd t2) (ratR.add e f) := fun p hp =>
  me_tr _ _ _ _ _ _ e f (q_bd g hg a b d t p hp) (q_bd g hg a' b' d' t' p hp) (q_bd g hg a2 b2' d2 t2 p hp) (pf_ge g hg a b d t) (pf_ge g hg a' b' d' t') (pf_ge g hg a2 b2' d2 t2) (h p hp) (k p hp)

theorem mb_mono (a b d t a' b' d' t' : Nat) (e f : Q) (hef : ratO.le e f) (h : MB g (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e) :
    MB g (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') f := fun p hp => me_mono _ _ _ _ e f (pf_ge g hg a b d t) (pf_ge g hg a' b' d' t') hef (h p hp)

/-! ## the losses under one doubling -/

/-- **2.2 for each side** -/
theorem lone (a b d t : Nat) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 500)) (h : Lz g (a, b, d, t) e e e e) :
    Lz g (a, b, d, dd t) (ratR.mul (l 22000) e) (ratR.mul (l 22000) e) (ratR.mul (l 22000) e) (ratR.mul (l 22000) e) := by
  have q0 := SphPos.sq0 e
  have q1 : ratO.le (ratR.mul e e) (l 25) := ratO.le_trans _ _ _ (FreeIter.q2_le _ _ he h1) (le_dec (.mul (.l 500) (.l 500)) (.l 25) (by decide +kernel))
  have P : ∀ n s, ratO.le ratR.zero s → ratO.le ratR.zero (ratR.mul (l n) s) := fun n s hs => ratO.mul_nonneg _ _ (lnn n) hs
  have h' : Lz g (a, b, d, t) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) (ratR.mul (l 10000) e) := by
    have w : ratO.le e (ratR.mul (l 10000) e) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul e).symm) (FreeIter.mr _ _ _ (le_dec .o (.l 10000) (by decide +kernel)) he)
    exact lweak g hg _ _ _ _ _ _ h w w w w
  have g1 := n1 (l 10000) (l 5010) (l 25) e (lnn _) q1 (le_dec (.add (.mul (.l 10000) (.l 10000)) (.mul (.mul (.l 5010) (.mul (.l 10000) (.l 10000))) (.l 25))) (.add (.l 5010) (.l 5010)) (by decide +kernel))
  have y1 : ratO.le (ratR.mul (l 5010) (ratR.mul e e)) (ratR.mul (l 251) e) := by
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (lnn 5010) he) (UVRec.to_sub ratR ratO _ _ h1)
    have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.mul (.l 5010) (.l 500)) (.l 251) (by decide +kernel))) he
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    change ratR.add _ (ratR.mul (ratR.add (l 251) (ratR.neg (ratR.mul (l 5010) (l 500)))) e) = _
    generalize l 500 = u
    generalize l 5010 = v
    lib_ring
  have a1 := n2 (l 10000) (l 251) (l 22000) (l 500) e _ (lnn _) (lnn _) he h1 y1
    (le_dec (.add (.add (.add (.l 10000) (.l 10000)) (.mul (.mul (.l 10000) (.l 10000)) (.l 500))) (.mul (.l 251) (.mul (.add .o (.mul (.l 10000) (.l 500))) (.add .o (.mul (.l 10000) (.l 500)))))) (.l 22000) (by decide +kernel))
  have s := lstep g hg a b d t _ _ _ _ _ _ _ _ h' (P _ _ he) (P _ _ he) (P _ _ he) (P _ _ q0) g1 a1 a1 a1
  exact lweak g hg _ _ _ _ _ _ s (ratO.le_refl _) (ratO.le_refl _) (ratO.le_refl _) (ratO.le_trans _ _ _ y1 (FreeIter.mr _ _ _ (le_dec (.l 251) (.l 22000) (by decide +kernel)) he))

/-! ## all four sides -/

/-- **the change of the means when all sides are doubled** -/
theorem cyc_mean (i r : Nat) (hr : r = Mj (i + 2)) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) (h : Lz g (r, r, r, r) e e e e) :
    MB g (sd r, sd r, sd r, sd r) (sd (dd r), sd (dd r), sd (dd r), sd (dd r)) (ratR.mul (l 374000) e) := by
  have P : ∀ s, ratO.le ratR.zero s → ratO.le ratR.zero (ratR.mul (l 22000) s) := fun s hs => ratO.mul_nonneg _ _ (lnn _) hs
  have U : ∀ s n k, ClosedCyc.le (.mul (.l 22000) (.l n)) (.l k) = true → ratO.le s (l n) → ratO.le (ratR.mul (l 22000) s) (l k) := fun s n k c hs =>
    ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) hs) (le_dec (.mul (.l 22000) (.l n)) (.l k) c)
  have p1 := P e he
  have p2 := P _ p1
  have p3 := P _ p2
  have u1 := U e 100 220 (by decide +kernel) h1
  have u2 := U _ 220 484 (by decide +kernel) u1
  have u3 := U _ 484 1065 (by decide +kernel) u2
  have L : ∀ n k, ClosedCyc.le (.l n) (.l k) = true → ratO.le (l n) (l k) := fun n k c => le_dec (.l n) (.l k) c
  have a1 := lone g hg r r r r e he (ratO.le_trans _ _ _ h1 (L _ _ (by decide +kernel))) h
  have m1 := st3 g hg i r hr r r r _ _ _ e h he (ratO.le_trans _ _ _ h1 (L _ _ (by decide +kernel)))
  have a1' : Lz g (r, r, dd r, r) _ _ _ _ := ex_a g _ _ _ _ _ a1
  have a2 := lone g hg r r (dd r) r _ p1 (ratO.le_trans _ _ _ u1 (L _ _ (by decide +kernel))) a1'
  have m2 := mbA g _ r r r (dd r) r r (dd r) (dd r) (st3 g hg i r hr r r (dd r) _ _ _ _ a1' p1 (ratO.le_trans _ _ _ u1 (L _ _ (by decide +kernel))))
  have a2' : Lz g (dd r, dd r, r, r) _ _ _ _ := ex_b g _ _ _ _ _ a2
  have a3 := lone g hg (dd r) (dd r) r r _ p2 (ratO.le_trans _ _ _ u2 (L _ _ (by decide +kernel))) a2'
  have m3 := mbB g _ r r (dd r) (dd r) r (dd r) (dd r) (dd r) (st3 g hg i r hr (dd r) (dd r) r _ _ _ _ a2' p2 (ratO.le_trans _ _ _ u2 (L _ _ (by decide +kernel))))
  have a3' : Lz g (dd r, dd r, dd r, r) _ _ _ _ := ex_a g _ _ _ _ _ a3
  have m4 := mbB g _ r (dd r) (dd r) (dd r) (dd r) (dd r) (dd r) (dd r) (mbA g _ (dd r) (dd r) r (dd r) (dd r) (dd r) (dd r) (dd r)
    (st3 g hg i r hr (dd r) (dd r) (dd r) _ _ _ _ a3' p3 (ratO.le_trans _ _ _ u3 (L _ _ (by decide +kernel)))))
  have t := mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 m2) (mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ m3 m4)
  refine mb_mono g hg _ _ _ _ _ _ _ _ _ _ ?_ t
  have c := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.add (.add (.add .o .o) (.add (.l 22000) (.l 22000))) (.add (.add (.mul (.l 22000) (.l 22000)) (.mul (.l 22000) (.l 22000)))
    (.add (.mul (.l 22000) (.mul (.l 22000) (.l 22000))) (.mul (.l 22000) (.mul (.l 22000) (.l 22000)))))) (.l 374000) (by decide +kernel))) he
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_)
  change ratR.mul (ratR.add (l 374000) (ratR.neg (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add (l 22000) (l 22000))) (ratR.add (ratR.add (ratR.mul (l 22000) (l 22000)) (ratR.mul (l 22000) (l 22000)))
    (ratR.add (ratR.mul (l 22000) (ratR.mul (l 22000) (l 22000))) (ratR.mul (l 22000) (ratR.mul (l 22000) (l 22000)))))))) e = _
  generalize l 374000 = v
  generalize l 22000 = u
  lib_ring

/-! ## the limit -/

omit hg in
theorem dn_mj (i : Nat) : ∀ j, ClosedCyc.dn (Mj i) j = Mj (i + j)
  | 0 => rfl
  | j + 1 => congrArg dd (dn_mj i j)

omit hg in
/-- ep falls by the factor 0.6483 at least -/
theorem ep_dn (j : Nat) : ratO.le (ep (j + 1)) (ratR.mul (l 6483) (ep j)) := by
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (lnn 648300) (ep_nn j)) (UVRec.to_sub ratR ratO _ _ (ep_le j))
  have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.mul (.l 648300) (.l 100)) (.l 6483) (by decide +kernel))) (ep_nn j)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
  change ratR.add _ (ratR.mul (ratR.add (l 6483) (ratR.neg (ratR.mul (l 648300) (l 100)))) (ep j)) = ratR.add (ratR.mul (l 6483) (ep j)) (ratR.neg (ratR.mul (l 648300) (ratR.mul (ep j) (ep j))))
  generalize l 648300 = u
  generalize l 6483 = v
  generalize l 100 = w
  generalize ep j = x
  lib_ring

/-- the box after j doublings of all sides -/
abbrev bn (r j : Nat) : St := (sd (ClosedCyc.dn r j), sd (ClosedCyc.dn r j), sd (ClosedCyc.dn r j), sd (ClosedCyc.dn r j))

/-- **the means converge** -/
theorem mean_lim (i r : Nat) (hr : r = Mj (i + 2)) (h : Start g (r, r, r, r)) : ∀ k j, MB g (bn r j) (bn r (j + k)) (ratR.mul (l 1070000) (ep j))
  | 0, j => mb_mono g hg _ _ _ _ _ _ _ _ ratR.zero _ (ratO.mul_nonneg _ _ (lnn _) (ep_nn j)) (fun _ _ => me_rf _ _)
  | k + 1, j => by
    have c := cyc_mean g hg (i + j) (ClosedCyc.dn r j) (by
      rw [hr, dn_mj]
      exact congrArg Mj (by lib_nat)) (ep j) (ep_nn j) (ep_le j) (exp_loss g hg r h j)
    have d := mean_lim i r hr h k (j + 1)
    rw [show j + 1 + k = j + (k + 1) by lib_nat] at d
    refine mb_mono g hg _ _ _ _ _ _ _ _ _ _ ?_ (mb_tr g hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ c d)
    have a := LimLe.le_mulr _ _ _ (lnn 1070000) (ep_dn j)
    have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.add (.l 374000) (.mul (.l 1070000) (.l 6483))) (.l 1070000) (by decide +kernel))) (ep_nn j)
    refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) a) ?_
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
    change ratR.mul (ratR.add (l 1070000) (ratR.neg (ratR.add (l 374000) (ratR.mul (l 1070000) (l 6483))))) (ep j) = _
    generalize l 1070000 = u
    generalize l 6483 = v
    generalize l 374000 = w
    generalize ep j = x
    lib_ring

end

/-! ## from the condition on one box -/

theorem dbl_inj : ∀ a b : Nat, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => Nat.noConfusion (h.trans (show b + 1 + (b + 1) = (b + b + 1) + 1 by lib_nat))
  | a + 1, 0, h => Nat.noConfusion ((show (a + a + 1) + 1 = a + 1 + (a + 1) by lib_nat).trans h)
  | a + 1, b + 1, h => congrArg (· + 1) (dbl_inj a b (Nat.succ.inj (Nat.succ.inj (((show (a + a + 1) + 1 = a + 1 + (a + 1) by lib_nat).trans h).trans (show b + 1 + (b + 1) = (b + b + 1) + 1 by lib_nat)))))

theorem mj_pow : ∀ i, sd (Mj i) = 2 ^ (i + 2)
  | 0 => rfl
  | i + 1 => by
    show dd (dd (Mj i + Mj i + 1)) + 1 = 2 ^ (i + 2) * 2
    rw [← mj_pow i]
    show dd (dd (Mj i + Mj i + 1)) + 1 = (dd (dd (Mj i)) + 1) * 2
    unfold dd
    lib_nat

theorem sd_inj (a b : Nat) (h : sd a = sd b) : a = b := by
  have h1 : dd a + dd a = dd b + dd b := Nat.succ.inj (Nat.succ.inj h)
  have h2 : a + a = b + b := Nat.succ.inj (dbl_inj _ _ h1)
  exact dbl_inj _ _ h2

/-- **one box with the condition of ym/ClosedOne** -/
theorem mean_ls (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (h : Ls g k (l 10170)) :
    ∃ r, (∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j)) ∧ ∀ j n, MB g (bn r j) (bn r (j + n)) (ratR.mul (l 1070000) (ep j)) := by
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k h
  have s := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  exact ⟨_, fun j => ClosedCyc.sd_pow _ _ e5 j, fun j n => mean_lim g hg (k + 3) _ (sd_inj _ _ (e5.trans (mj_pow (k + 3 + 2)).symm)) s n j⟩

/-- **small β** -/
theorem mean_small : ∃ G0, Pos ratR ratO G0 ∧ ∃ k, ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 →
    ∃ r, (∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j)) ∧ ∀ j n, MB g (bn r j) (bn r (j + n)) (ratR.mul (l 1070000) (ep j)) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  exact ⟨G0, p0, k, fun g hg hl => mean_ls g hg k (h g hg hl)⟩

end MeanLim

#print axioms MeanLim.lone
#print axioms MeanLim.cyc_mean
#print axioms MeanLim.mean_lim
#print axioms MeanLim.mean_ls
#print axioms MeanLim.mean_small
