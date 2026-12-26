/-
  ym/GSeq — T45, CL1-b3, step 4b, route 3, step 3-4d: the partition functions of the boxes with free sides as sequences in the order.
    zn        the partition function of the box s truncated at the order 2 m + 2, as a sequence in m
    zn_bd     one bound for all orders
    zn_low    **zn ≥ 1 for every box with sides at least 2, for all signs**
    zn01, zn12, zn23   the exchange of two neighbouring directions
    tn_cl     the normalised trace over the time steps is close to zn (ym/TrBox) in the sense of ym/LimLe
  Lean 4 core only, no axioms.
-/
import ym.LimLe
import ym.TrFlux
import ym.ZNGBound

namespace GSeq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer LatKer BoxKer StepAct TrunProd TrBox LimLe
open TwistBox (St inc rg fm mem_fm pls YL)
open RadMom (ab ab_add ab_nn ab_le)
open ExpProdE (prodR sumR expR)
open ExpRat (cfQ)
open LinkIntegral (pwR)
open GBox

/-! ## bounds -/

theorem ab_pw (x b : Q) (h : ab ratR ratO x b) : ∀ k, ab ratR ratO (pwR ratR x k) (pwR ratR b k)
  | 0 => ab_self _ one_nn
  | k + 1 => ab_mul2 _ _ _ _ (ab_pw x b h k) h

theorem ab_sum (f g : Nat → Q) (h : ∀ k, ab ratR ratO (f k) (g k)) : ∀ n, ab ratR ratO (sumR ratR f n) (sumR ratR g n)
  | 0 => ab_self _ (ratO.le_refl _)
  | n + 1 => ab_add ratR ratO _ _ _ _ (ab_sum f g h n) (h n)

theorem ab_exp (N : Nat) (x b : Q) (h : ab ratR ratO x b) : ab ratR ratO (expR ratR cfQ N x) (expR ratR cfQ N b) :=
  ab_sum _ _ (fun k => ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn k)) (ab_pw x b h k)) (N + 1)

theorem exp_zero : ∀ N, expR ratR cfQ N ratR.zero = ratR.one
  | 0 => by
    show ratR.add ratR.zero (ratR.mul ratR.one ratR.one) = ratR.one
    lib_ring
  | N + 1 => by
    show ratR.add (expR ratR cfQ N ratR.zero) (ratR.mul (cfQ (N + 1)) (ratR.mul (pwR ratR ratR.zero N) ratR.zero)) = ratR.one
    rw [exp_zero N]
    generalize cfQ (N + 1) = c
    generalize pwR ratR ratR.zero N = p
    lib_ring

/-- the bound of the action -/
def bA (s : St) (β : Q) : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul β ratR.one) ratR.one) pls) (stG s)

theorem act_ab (s : St) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (β : Q) (hβ : ratO.le ratR.zero β) (u : St → Nat → TwistGap.H4 Q)
    (hu : ∀ z μ, TwistGap.qn ratR (u z μ) = ratR.one) : ab ratR ratO (Act s σ β u) (bA s β) :=
  ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ => ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self β hβ) (hσ z p)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))))

theorem int_ab (n : Nat) (F : MP) (C : Q) (h : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (evC SU2.N F c) C) : ab ratR ratO (integN SU2 haarSU2 n F) C := by
  have k : ∀ T, integN SU2 haarSU2 n (mpC T) = T := fun T => HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok n) T
  have k' : ∀ (T : Q) (c : Cf), evC SU2.N (mpC T) c = T := fun T c => evP_C _ T
  have a : ratO.le (integN SU2 haarSU2 n F) C := ratO.le_trans _ _ _ (int_mono n F (mpC C) (fun c hc uc => ratO.le_trans _ _ _ (h c hc uc).1 (R2aAbs.leq ratR ratO _ _ (k' C c).symm)))
    (R2aAbs.leq ratR ratO _ _ (k C))
  have b : ratO.le (ratR.neg C) (integN SU2 haarSU2 n F) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (k (ratR.neg C)).symm)
    (int_mono n (mpC (ratR.neg C)) F (fun c hc uc => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (k' (ratR.neg C) c)) (by
      apply UVRec.of_sub ratR ratO
      refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ (h c hc uc).2) (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring)))
  refine ⟨a, ?_⟩
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ b) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-! ## the sequence -/

/-- the order of truncation -/
def od (m : Nat) : Nat := 2 * m + 2

def zn (s : St) (σ : St → Nat × Nat → Q) (β : Q) : Sq := fun m => ratR.mul (cfQ (od m)) (ZG s σ β (od m))

theorem zn_int (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : zn s σ β m = integN SU2 haarSU2 (nG s) (mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s σ)) (od m))) :=
  (HaarGenE.integN_smul SU2 haarSU2 _ _ _).symm

/-- **one bound for all orders** -/
theorem zn_bd (s : St) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (β : Q) (hβ : ratO.le ratR.zero β) : Bd (zn s σ β) := by
  have b0 : ratO.le ratR.zero (bA s β) := ab_nn ratR ratO _ _ (act_ab s σ hσ β hβ (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => by
    dsimp only [TwistGap.qn, TwistGap.nr, TwistGap.dot]
    lib_ring))
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif (bA s β) b0
  refine ⟨_, add_nn _ _ (ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn N1 _ b0) (add_nn _ _ one_nn one_nn), fun m => ?_⟩
  rw [zn_int]
  refine int_ab _ _ _ (fun c hc uc => ?_)
  rw [TrBox.ev_sc, zg_val s σ β (od m) c hc uc, e_norm]
  exact ab_le ratR ratO _ _ _ (ab_exp (od m) _ _ (act_ab s σ hσ β hβ _ (fun z μ => UnitAct.lq_un c _ uc))) (h1 (od m))

/-! ## the lower bound -/

def Big (s : St) : Prop := 1 < s.1 ∧ 1 < s.2.1 ∧ 1 < s.2.2.1 ∧ 1 < s.2.2.2

theorem ix_ne (s z z' : St) (μ ν : Nat) (hz : InS s z) (hz' : InS s z') (hμ : μ < 4) (hν : ν < 4) (h : (z, μ) ≠ (z', ν)) : Nat.beq (ix s z μ) (ix s z' ν) = false :=
  SMatLook.beq_f (fun e => h (((C4 s).de (z, μ) ⟨hz, hμ⟩).symm.trans ((congrArg (C4 s).dec e).trans ((C4 s).de (z', ν) ⟨hz', hν⟩))))

/-- the first link of a plaquette occurs once -/
theorem lg_first (s : St) (hs : Big s) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) :
    LinkSign.σp (ix s z p.1) (ix s z p.1, ix s (nx s z p.1) p.2, ix s (nx s z p.2) p.1, ix s z p.2) = ratR.neg ratR.one := by
  have K : ∀ μ ν, μ < 4 → ν < 4 → μ ≠ ν → nx s z ν ≠ z → LinkSign.σp (ix s z μ) (ix s z μ, ix s (nx s z μ) ν, ix s (nx s z ν) μ, ix s z ν) = ratR.neg ratR.one := fun μ ν hμ hν n1 n2 => by
    unfold LinkSign.σp LinkSign.σl
    show ratR.mul (ratR.mul (ratR.mul (LinkSign.sgB (Nat.beq (ix s z μ) (ix s z μ))) (LinkSign.sgB (Nat.beq (ix s z μ) (ix s (nx s z μ) ν))))
      (LinkSign.sgB (Nat.beq (ix s z μ) (ix s (nx s z ν) μ)))) (LinkSign.sgB (Nat.beq (ix s z μ) (ix s z ν))) = _
    rw [RevBlock.beq_rfl, ix_ne s z _ μ ν hz (nx_in s z hz μ) hμ hν (fun e => n1 (congrArg Prod.snd e)),
      ix_ne s z _ μ μ hz (nx_in s z hz ν) hμ hμ (fun e => n2 (congrArg Prod.fst e).symm), ix_ne s z z μ ν hz hz hμ hν (fun e => n1 (congrArg Prod.snd e))]
    show ratR.mul (ratR.mul (ratR.mul (ratR.neg ratR.one) ratR.one) ratR.one) ratR.one = ratR.neg ratR.one
    lib_ring
  have c1 : nx s z 1 ≠ z := fun e => TwistRat.inc_ne _ _ hs.2.1 (congrArg (fun z : St => z.2.1) e)
  have c2 : nx s z 2 ≠ z := fun e => TwistRat.inc_ne _ _ hs.2.2.1 (congrArg (fun z : St => z.2.2.1) e)
  have c3 : nx s z 3 ≠ z := fun e => TwistRat.inc_ne _ _ hs.2.2.2 (congrArg (fun z : St => z.2.2.2) e)
  exact all6 (fun p => LinkSign.σp (ix s z p.1) (ix s z p.1, ix s (nx s z p.1) p.2, ix s (nx s z p.2) p.1, ix s z p.2) = ratR.neg ratR.one)
    (K 0 1 (by decide) (by decide) (by decide) c1) (K 0 2 (by decide) (by decide) (by decide) c2) (K 0 3 (by decide) (by decide) (by decide) c3)
    (K 1 2 (by decide) (by decide) (by decide) c2) (K 1 3 (by decide) (by decide) (by decide) c3) (K 2 3 (by decide) (by decide) (by decide) c3) p hp

theorem int_Lg (s : St) (hs : Big s) (σ : St → Nat × Nat → Q) (β : Q) : integN SU2 haarSU2 (nG s) (YL SU2.N β (Lg s σ)) = ratR.zero :=
  TwistRat.int_YL _ β _ (fun e he => by
    obtain ⟨z, hz, he⟩ := mem_fm _ _ _ he
    obtain ⟨p, hp, he⟩ := mem_fm _ _ _ he
    have hz' := stG_in s z hz
    cases he with
    | head => exact TwistRat.int_w _ (ix s z p.1) _ _ _ _ (ix_lt s z p.1 hz' (TwistBox.pls_lt p hp).1) (lg_first s hs z hz' p hp)
    | tail _ h' => exact nomatch h')

/-- **the partition functions are at least 1** -/
theorem zn_low (s : St) (hs : Big s) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : ratO.le ratR.one (zn s σ β m) := by
  have J := TwistRat.jen0 (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) (YL SU2.N β (Lg s σ)) (int_Lg s hs σ β) m
  have e : (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)).I (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) (YL SU2.N β (Lg s σ)) (2 * m + 2)) = ZG s σ β (od m) :=
    (int_eq (nG s) _ _ (fun c _ _ => (eh_val (YL 2 β (Lg s σ)) (od m) c).trans
      (LinkSign.ev_EHg SU2 haarSU2 HaarOKSU2.haar_ok (nG s) (valOf 8 c) (YL SU2.N β (Lg s σ)) (od m)).symm)).symm
  rw [e] at J
  have q := le_mulr _ _ _ (ExpRat.cfQ_nn (od m)) J
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) q
  exact ((e_norm (od m) ratR.zero).trans (exp_zero (od m))).symm

/-! ## the exchange of the directions -/

theorem zn01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : zn s (g01 σ) β m = zn (w01 s) σ β m := congrArg (ratR.mul (cfQ (od m))) (swap01 s σ β (od m))

theorem zn12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : zn s (g12 σ) β m = zn (w12 s) σ β m := congrArg (ratR.mul (cfQ (od m))) (swap12 s σ β (od m))

theorem zn23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : zn s (g23 σ) β m = zn (w23 s) σ β m := congrArg (ratR.mul (cfQ (od m))) (swap23 s σ β (od m))

/-! ## the traces -/

/-- the normalised trace of n + 1 steps -/
def tn (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (ε : Nat → Nat → Bool) : Sq := fun m => ratR.mul (TimeLay.pr (fun _ => cfQ (od m)) (n + 1)) (TrB L n (od m) g σ ε)

/-- **the normalised trace is close to the partition function** -/
theorem tn_cl (L : Tr) (n : Nat) (g : Q) (hg : ratO.le ratR.zero g) (σ : Tr → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (ε : Nat → Nat → Bool)
    (he : ∀ j, SliceTwist.Su (L.1 * L.2.1 * L.2.2 * 3) (ε j)) (hF : ∀ j, Flat (ε j) (Ps L σ)) :
    Eq2 (tn L n g σ ε) (zn (bx L n) (sg4 L σ ε) (ratR.mul g (ratR.add ratR.one ratR.one))) := fun δ hδ => by
  obtain ⟨N0, h⟩ := tr_box L n g hg σ hσ ε he hF δ (LimLe.to_nn δ hδ.1) hδ.2
  refine ⟨N0, fun i => ?_⟩
  have a := h (N0 + (i + i) + 2)
  rw [show N0 + (N0 + (i + i) + 2) = od (N0 + i) by
    show _ = 2 * (N0 + i) + 2
    lib_nat] at a
  constructor
  · apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a.1) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold tn zn
    lib_ring
  · apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a.2) (R2aAbs.leq ratR ratO _ _ ?_)
    unfold tn zn
    lib_ring

/-- the constants of N! for a product of two traces -/
theorem pr_add (c : Q) (a : Nat) : ∀ b, TimeLay.pr (fun _ => c) (a + b) = ratR.mul (TimeLay.pr (fun _ => c) a) (TimeLay.pr (fun _ => c) b)
  | 0 => by
    show TimeLay.pr (fun _ => c) a = ratR.mul (TimeLay.pr (fun _ => c) a) ratR.one
    lib_ring
  | b + 1 => by
    show ratR.mul (TimeLay.pr (fun _ => c) (a + b)) c = ratR.mul (TimeLay.pr (fun _ => c) a) (ratR.mul (TimeLay.pr (fun _ => c) b) c)
    rw [pr_add c a b]
    lib_ring

end GSeq

#print axioms GSeq.ab_exp
#print axioms GSeq.zn_bd
#print axioms GSeq.zn_low
#print axioms GSeq.zn12
#print axioms GSeq.tn_cl
#print axioms GSeq.pr_add
