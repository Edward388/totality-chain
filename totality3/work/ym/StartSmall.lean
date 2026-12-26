/-
  ym/StartSmall — T45, CL1-b3, step 4b, route 3, step 3-5b1g, path 1: the finite condition of ym/ClosedCyc holds at small coupling.
    ex_up      (1 − x) E_N(x) ≤ 1 for x ≥ 0 and all N, E_N the truncated exponential
    zn_up      (1 − β K(s)) zn ≤ 1 for the partition functions of the box s, K(s) the number of its plaquettes
    start_box  **for every box r: if β Kt(r) ≤ 1/1000 then Start holds**, Kt(r) the sum of the K of the box and of its four halves
    small_all  **there is g1 > 0 such that ratS k β ≥ 99/100 for all k ≥ 2 and all 0 ≤ β ≤ 2 g1**, in the limit of the order of truncation
  So ClosedCyc.Start is not an empty hypothesis.  The interval is very short: it shrinks with the number of plaquettes of the first box, and
  no statement is made at larger couplings.  Lean 4 core only, no axioms.
-/
import ym.ClosedCyc

namespace StartSmall

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LatKer TrunProd LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc
open TwistBox (St)
open RadMom (ab ab_le ab_nn)
open ExpProdE (expR)
open ExpRat (cfQ)
open LinkIntegral (pwR)
open YMChain (Pos)
open SU2Char (cN)

/-! ## the truncated exponential -/

theorem cf_dec (k : Nat) : ratO.le (cfQ (k + 1)) (cfQ k) := by
  have a := fc_cf k
  have b : ratR.mul (ratR.mul (cN ratR (k + 1)) (fc k)) (cfQ (k + 1)) = ratR.one := fc_cf (k + 1)
  have c := B2Box.cN_nn ratR ratO one_nn k
  have d := ExpRat.cfQ_nn (k + 1)
  have e : cfQ k = ratR.mul (ratR.add ratR.one (cN ratR k)) (cfQ (k + 1)) := by
    refine Eq.trans (b := ratR.mul (cfQ k) (ratR.mul (ratR.mul (cN ratR (k + 1)) (fc k)) (cfQ (k + 1)))) ?_ ?_
    · rw [b]
      lib_ring
    · refine Eq.trans (b := ratR.mul (ratR.mul (fc k) (cfQ k)) (ratR.mul (cN ratR (k + 1)) (cfQ (k + 1)))) (by lib_ring) ?_
      rw [a]
      exact ratR.one_mul _
  rw [e]
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ c d) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem pw_nn (x : Q) (hx : ratO.le ratR.zero x) : ∀ k, ratO.le ratR.zero (pwR ratR x k)
  | 0 => one_nn
  | k + 1 => ratO.mul_nonneg _ _ (pw_nn x hx k) hx

theorem ex_up' (x : Q) (hx : ratO.le ratR.zero x) : ∀ N, ratO.le (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg x)) (expR ratR cfQ N x)) (ratR.mul (cfQ N) (pwR ratR x (N + 1)))) ratR.one
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg x)) (ratR.add ratR.zero (ratR.mul ratR.one ratR.one))) (ratR.mul ratR.one (ratR.mul ratR.one x)) = ratR.one
    lib_ring)
  | N + 1 => by
    have a := UVRec.to_sub ratR ratO _ _ (ex_up' x hx N)
    have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (cf_dec N)) (pw_nn x hx (N + 1))
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.add ratR.one (ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg x)) (ratR.add (expR ratR cfQ N x) (ratR.mul (cfQ (N + 1)) (pwR ratR x (N + 1))))) (ratR.mul (cfQ (N + 1)) (ratR.mul (pwR ratR x (N + 1)) x))))
    generalize expR ratR cfQ N x = e
    generalize cfQ (N + 1) = c
    generalize cfQ N = c'
    generalize pwR ratR x (N + 1) = p
    lib_ring

/-- **(1 − x) E_N(x) ≤ 1** -/
theorem ex_up (x : Q) (hx : ratO.le ratR.zero x) (N : Nat) : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg x)) (expR ratR cfQ N x)) ratR.one := by
  have a := UVRec.to_sub ratR ratO _ _ (ex_up' x hx N)
  have b := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn N) (pw_nn x hx (N + 1))
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-! ## the bound of the action -/

theorem ss_sc {A : Type} (c : Q) (f h : A → Q) (e : ∀ a, f a = ratR.mul c (h a)) : ∀ l : List A, ss f l = ratR.mul c (ss h l)
  | [] => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | a :: l => by
    show ratR.add (f a) (ss f l) = ratR.mul c (ratR.add (h a) (ss h l))
    rw [e a, ss_sc c f h e l]
    lib_ring

theorem ss_nn {A : Type} (f : A → Q) (h : ∀ a, ratO.le ratR.zero (f a)) : ∀ l : List A, ratO.le ratR.zero (ss f l)
  | [] => ratO.le_refl _
  | a :: l => LimLe.add_nn _ _ (h a) (ss_nn f h l)

/-- the number of plaquettes -/
def KK (s : St) : Q := ss (fun _ => ss (fun _ => ratR.one) TwistBox.pls) (GBox.stG s)

theorem kk_nn (s : St) : ratO.le ratR.zero (KK s) := ss_nn _ (fun _ => ss_nn _ (fun _ => one_nn) _) _

theorem ba_kk (s : St) (β : Q) : bA s β = ratR.mul β (KK s) :=
  ss_sc β _ _ (fun _ => ss_sc β _ _ (fun _ => by lib_ring) _) _

/-- **the upper bound** -/
theorem zn_up (s : St) (F : List (Nat × Nat)) (β y : Q) (hβ : ratO.le ratR.zero β) (h : ratO.le (ratR.mul β (KK s)) y) (y1 : ratO.le y ratR.one) (m : Nat) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg y)) (PF s F β m)) ratR.one := by
  have hσ : ∀ z p, ab ratR ratO (TwistBox.sg F z p) ratR.one := fun z p => by
    unfold TwistBox.sg
    cases (TwistBox.inF p F && (Nat.beq (TwistBox.co z p.1) 0 && Nat.beq (TwistBox.co z p.2) 0)) with
    | true => exact ab_neg' 
    | false => exact ab_self _ one_nn
  have x0 : ratO.le ratR.zero (ratR.mul β (KK s)) := ratO.mul_nonneg _ _ hβ (kk_nn s)
  have a : ratO.le (PF s F β m) (expR ratR cfQ (od m) (ratR.mul β (KK s))) := by
    show ratO.le (zn s (TwistBox.sg F) β m) _
    rw [zn_int]
    refine (int_ab _ _ _ (fun c hc uc => ?_)).1
    rw [TrBox.ev_sc, GBox.zg_val s _ β (od m) c hc uc, TrBox.e_norm, ← ba_kk]
    exact ab_exp (od m) _ _ (act_ab s _ hσ β hβ _ (fun z μ => UnitAct.lq_un c _ uc))
  have b := ex_up _ x0 (od m)
  have E0 : ratO.le ratR.zero (expR ratR cfQ (od m) (ratR.mul β (KK s))) := ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn _ _ x0
  have p := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ y1) (UVRec.to_sub ratR ratO _ _ a)
  have q := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h) E0
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ p q) (UVRec.to_sub ratR ratO _ _ b)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring
where
  ab_neg' : ab ratR ratO (ratR.neg ratR.one) ratR.one := TrBox.ab_neg _ _ (ab_self _ one_nn)

/-! ## the condition on one box -/

def Kt (r : St) : Q := ratR.add (KK (bb r)) (ratR.add (ratR.add (KK (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2)) (KK (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2)))
  (ratR.add (KK (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2)) (KK (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2))))

theorem le_l (a b : Q) (hb : ratO.le ratR.zero b) : ratO.le a (ratR.add a b) := by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ hb (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem le_r (a b : Q) (hb : ratO.le ratR.zero b) : ratO.le a (ratR.add b a) := by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ hb (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem loss_of (h z : Q) (h1 : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (l 10))) h) ratR.one) (h0 : ratO.le ratR.zero h) (z1 : ratO.le ratR.one z) :
    ratO.le (ratR.mul h h) (ratR.mul (l 10100) z) := by
  have n : ratO.le ratR.one (ratR.mul (l 10100) (ratR.mul (ratR.add ratR.one (ratR.neg (l 10))) (ratR.add ratR.one (ratR.neg (l 10))))) :=
    le_dec .o (.mul (.l 10100) (.mul (.add .o (.neg (.l 10))) (.add .o (.neg (.l 10))))) (by decide +kernel)
  have c0 : ratO.le ratR.zero (l 10100) := le_dec .z (.l 10100) (by decide +kernel)
  have e0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (l 10))) := le_dec .z (.add .o (.neg (.l 10))) (by decide +kernel)
  have a := UVRec.to_sub ratR ratO _ _ h1
  have t := LimLe.add_nn _ _ a (ratO.mul_nonneg _ _ a (ratO.mul_nonneg _ _ e0 h0))
  have u := ratO.mul_nonneg _ _ c0 t
  have v := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ n) (SphPos.sq0 h)
  have w := ratO.mul_nonneg _ _ c0 (UVRec.to_sub ratR ratO _ _ z1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ u v) w) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize l 10100 = c
  generalize l 10 = y
  lib_ring

theorem ratio_of (a b : Q) (h : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (l 10))) a) ratR.one) (a0 : ratO.le ratR.zero a) (b1 : ratO.le ratR.one b) :
    ratO.le (ratR.mul (l 9900) a) b := by
  have n : ratO.le (l 9900) (ratR.add ratR.one (ratR.neg (l 10))) := le_dec (.l 9900) (.add .o (.neg (.l 10))) (by decide +kernel)
  have p := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ n) a0
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ p (UVRec.to_sub ratR ratO _ _ h)) (UVRec.to_sub ratR ratO _ _ b1)) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize l 9900 = c
  generalize l 10 = y
  lib_ring

/-- **every box satisfies the condition at small coupling** -/
theorem start_box (g : Q) (hg : ratO.le ratR.zero g) (r : St) (h : ratO.le (ratR.mul (b2 g) (Kt r)) (l 10)) : Start g r := by
  have hβ := b2_nn g hg
  have y1 : ratO.le (l 10) ratR.one := le_dec (.l 10) .o (by decide +kernel)
  have k0 := kk_nn (bb r)
  have k1 := kk_nn (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2)
  have k2 := kk_nn (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2)
  have k3 := kk_nn (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2)
  have k4 := kk_nn (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2)
  have k12 := LimLe.add_nn _ _ k1 k2
  have k34 := LimLe.add_nn _ _ k3 k4
  have up : ∀ s F, ratO.le (KK s) (Kt r) → ∀ m, ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (l 10))) (PF s F (b2 g) m)) ratR.one := fun s F hs m =>
    zn_up s F (b2 g) (l 10) hβ (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ hβ hs) h) y1 m
  have e0 : ratO.le (KK (bb r)) (Kt r) := le_l _ _ (LimLe.add_nn _ _ k12 k34)
  have e1 : ratO.le (KK (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2)) (Kt r) := ratO.le_trans _ _ _ (le_l _ _ k2) (ratO.le_trans _ _ _ (le_l _ _ k34) (le_r _ _ k0))
  have e2 : ratO.le (KK (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2)) (Kt r) := ratO.le_trans _ _ _ (le_r _ _ k1) (ratO.le_trans _ _ _ (le_l _ _ k34) (le_r _ _ k0))
  have e3 : ratO.le (KK (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2)) (Kt r) := ratO.le_trans _ _ _ (le_l _ _ k4) (ratO.le_trans _ _ _ (le_r _ _ k12) (le_r _ _ k0))
  have e4 : ratO.le (KK (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2)) (Kt r) := ratO.le_trans _ _ _ (le_r _ _ k3) (ratO.le_trans _ _ _ (le_r _ _ k12) (le_r _ _ k0))
  have big : Big (bb r) := ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have low : ∀ s F, Big s → ∀ m, ratO.le ratR.one (PF s F (b2 g) m) := fun s F hs m => zn_low s hs _ _ m
  have L : ∀ s, Big s → ratO.le (KK s) (Kt r) → Le (ClosedStep.sq (PF s F0 (b2 g))) (cm (l 10100) (PF (bb r) F0 (b2 g))) := fun s hs k =>
    le_of _ _ (fun m => loss_of _ _ (up s _ k m) (nn_ge _ (low s _ hs m)) (low _ _ big m))
  have R : ∀ F F', Le (cm (l 9900) (PF (bb r) F (b2 g))) (PF (bb r) F' (b2 g)) := fun F F' =>
    le_of _ _ (fun m => ratio_of _ _ (up _ F e0 m) (nn_ge _ (low _ F big m)) (low _ F' big m))
  exact {
    l0 := L _ ⟨hd_big _, sd_big _, sd_big _, sd_big _⟩ e1
    l1 := L _ ⟨sd_big _, hd_big _, sd_big _, sd_big _⟩ e2
    l2 := L _ ⟨sd_big _, sd_big _, hd_big _, sd_big _⟩ e3
    l3 := L _ ⟨sd_big _, sd_big _, sd_big _, hd_big _⟩ e4
    rp := R _ _
    rq := R _ _
    sp := R _ _
    sq := R _ _ }

theorem pos_of (x c : Q) (h0 : ratO.le ratR.zero x) (h : ratO.le ratR.one (ratR.mul c x)) : Pos ratR ratO x := ⟨h0, fun e => by
  rw [e, show ratR.mul c ratR.zero = ratR.zero by lib_ring] at h
  exact HaarGenS.one_ne (ratO.le_antisymm _ _ h one_nn)⟩

/-- every box has an interval of couplings -/
theorem small_box (r : St) : ∃ g1, Pos ratR ratO g1 ∧ ∀ g, ratO.le ratR.zero g → ratO.le g g1 → Start g r := by
  have k : ratO.le ratR.zero (Kt r) := LimLe.add_nn _ _ (kk_nn _) (LimLe.add_nn _ _ (LimLe.add_nn _ _ (kk_nn _) (kk_nn _)) (LimLe.add_nn _ _ (kk_nn _) (kk_nn _)))
  have p10 : Pos ratR ratO (l 10) := pos_of (l 10) (l 10000000) (le_dec .z (.l 10) (by decide +kernel)) (le_dec .o (.mul (.l 10000000) (.l 10)) (by decide +kernel))
  generalize hK : Kt r = K at k
  obtain ⟨e, he, e2⟩ := part (ratR.add ratR.one (ratR.add K K)) (l 10) (pos_add _ _ one_pos (LimLe.add_nn _ _ k k)) p10
  refine ⟨e, he, fun g hg h => start_box g hg r ?_⟩
  rw [hK, ← e2]
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (ratO.mul_nonneg _ _ (LimLe.add_nn _ _ k k) (UVRec.to_sub ratR ratO _ _ h)) he.1) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.mul (ratR.add ratR.one (ratR.add K K)) e) (ratR.neg (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) K))
  lib_ring

/-- **an interval of couplings with the bound in all boxes** -/
theorem small_all : ∃ g1, Pos ratR ratO g1 ∧ ∀ g, ratO.le ratR.zero g → ratO.le g g1 → ∀ j, Le (fun _ => l 9900) (fun m => TwistRat.ratS (2 + j) (b2 g) (od m)) := by
  obtain ⟨g1, h1, h⟩ := small_box (0, 0, 0, dd 0)
  exact ⟨g1, h1, fun g hg hl => rat_all g hg 2 0 rfl (h g hg hl)⟩

end StartSmall

#print axioms StartSmall.cf_dec
#print axioms StartSmall.ex_up
#print axioms StartSmall.zn_up
#print axioms StartSmall.start_box
#print axioms StartSmall.small_all
