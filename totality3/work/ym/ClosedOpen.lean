/-
  ym/ClosedOpen — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the condition One of ym/ClosedOne as a function of the scale and of the coupling.
    one_cube   One for the box N⁴ gives Start (ym/ClosedCyc) for the box (32 N)⁴
    one_prop   **One at one scale N gives One at all scales 2^(5+j) N**
    ex_lip     |E_N(x) − E_N(y)| ≤ d E_(N−1)(b) for |x|, |y| ≤ b, |x − y| ≤ d, E_N the truncated exponential
    pf_lip     the partition functions change by at most C |β − β'|, with C independent of the order of truncation
    one_open   **if One holds at the coupling g for N then One holds for 32 N at all couplings near g**
  So the couplings at which One holds at some scale form an open set.  Where One fails at all scales, the loss of the doubling stays above
  17/1000 at all scales.  Nothing here shows that such couplings do not exist.
  Lean 4 core only, no axioms.
-/
import ym.StartSq

namespace ClosedOpen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut LatKer TrunProd LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedWide ClosedLoss ClosedOne StartSmall StartMean PlaqOrth
open TwistBox (St YL pls)
open RadMom (ab ab_le ab_nn ab_add)
open ExpProdE (expR sumR)
open ExpRat (cfQ)
open LinkIntegral (pwR)
open SU2Char (cN)
open YMChain (Pos)

/-! ## larger scales -/

theorem one_cube (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : One g n) : Start g (ClosedCyc.dn n 5, ClosedCyc.dn n 5, ClosedCyc.dn n 5, ClosedCyc.dn n 5) := by
  have hr := one_loss g n h
  have k := it_eq n 5
  generalize (n, n, n, n) = r at hr k
  generalize ClosedCyc.dn n 5 = p at k ⊢
  have h1 := cycz g hg r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l0_le (loss_sta g hg r hr) z1 z2 ClosedLoss.w3 ClosedLoss.w4
  have h2 := cyc4 g hg (it r 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 ClosedLoss.w5 ClosedLoss.w6 ClosedLoss.w7 ClosedLoss.w8
  have h3 := cyc4 g hg (it r 2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 ClosedLoss.w9 ClosedLoss.w10 ClosedLoss.w11 ClosedLoss.w12
  have h4 := cyc4 g hg (it r 3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 ClosedLoss.w13 ClosedLoss.w14 ClosedLoss.w15 ClosedLoss.w16
  have h5 := cyc4 g hg (it r 4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 ClosedLoss.w17 ClosedLoss.w18 ClosedLoss.w19 ClosedLoss.w20
  have k5 : d4 (it r 4) = (p, p, p, p) := k
  rw [k5] at h5
  exact weak g hg (p, p, p, p) _ _ _ _ h5 (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl)

theorem start_one (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : Start g (n, n, n, n)) : One g n :=
  le_tran _ _ _ h.l0 (cm_mono _ _ (ld 10100 10170 rfl) _ (pf_nb _ ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ _ (b2 g) (b2_nn g hg)))

/-- **all larger scales** -/
theorem one_prop (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : One g n) (j : Nat) : One g (ClosedCyc.dn (ClosedCyc.dn n 5) j) := by
  have a := all_box g hg _ (one_cube g hg n h) j
  rw [it_eq] at a
  exact start_one g hg _ a

/-! ## the exponential is Lipschitz -/

theorem cf_step (k : Nat) : ratR.mul (cN ratR (k + 1)) (cfQ (k + 1)) = cfQ k := by
  have a := fc_cf k
  have b : ratR.mul (ratR.mul (cN ratR (k + 1)) (fc k)) (cfQ (k + 1)) = ratR.one := fc_cf (k + 1)
  refine Eq.symm (Eq.trans (b := ratR.mul (cfQ k) (ratR.mul (ratR.mul (cN ratR (k + 1)) (fc k)) (cfQ (k + 1)))) ?_ ?_)
  · rw [b]
    lib_ring
  · refine Eq.trans (b := ratR.mul (ratR.mul (fc k) (cfQ k)) (ratR.mul (cN ratR (k + 1)) (cfQ (k + 1)))) (by lib_ring) ?_
    rw [a]
    exact ratR.one_mul _

theorem ab_eq (x x' b b' : Q) (e : x = x') (e' : b = b') (h : ab ratR ratO x b) : ab ratR ratO x' b' := by
  rw [← e, ← e']
  exact h

theorem pw_lip (x y b d : Q) (hx : ab ratR ratO x b) (hy : ab ratR ratO y b) (hd : ab ratR ratO (ratR.add x (ratR.neg y)) d) :
    ∀ k, ab ratR ratO (ratR.add (pwR ratR x (k + 1)) (ratR.neg (pwR ratR y (k + 1)))) (ratR.mul (cN ratR (k + 1)) (ratR.mul d (pwR ratR b k)))
  | 0 => ab_eq _ _ _ _ (by
      show _ = ratR.add (ratR.mul ratR.one x) (ratR.neg (ratR.mul ratR.one y))
      lib_ring) (by
      show _ = ratR.mul (ratR.add ratR.one ratR.zero) (ratR.mul d ratR.one)
      lib_ring) hd
  | k + 1 => by
    have a := ab_add ratR ratO _ _ _ _ (ab_mul2 _ _ _ _ (ab_pw x b hx (k + 1)) hd) (ab_mul2 _ _ _ _ (pw_lip x y b d hx hy hd k) hy)
    refine ab_eq _ _ _ _ ?_ ?_ a
    · show _ = ratR.add (ratR.mul (pwR ratR x (k + 1)) x) (ratR.neg (ratR.mul (pwR ratR y (k + 1)) y))
      generalize pwR ratR x (k + 1) = p
      generalize pwR ratR y (k + 1) = q
      lib_ring
    · show ratR.add (ratR.mul (ratR.mul (pwR ratR b k) b) d) (ratR.mul (ratR.mul (cN ratR (k + 1)) (ratR.mul d (pwR ratR b k))) b) = ratR.mul (ratR.add ratR.one (cN ratR (k + 1))) (ratR.mul d (ratR.mul (pwR ratR b k) b))
      generalize pwR ratR b k = p
      generalize cN ratR (k + 1) = c
      lib_ring

/-- **the Lipschitz bound** -/
theorem ex_lip (x y b d : Q) (hx : ab ratR ratO x b) (hy : ab ratR ratO y b) (hd : ab ratR ratO (ratR.add x (ratR.neg y)) d) :
    ∀ N, ab ratR ratO (ratR.add (expR ratR cfQ (N + 1) x) (ratR.neg (expR ratR cfQ (N + 1) y))) (ratR.mul d (expR ratR cfQ N b))
  | 0 => ab_eq _ _ _ _ (by
      show _ = ratR.add (ratR.add (ratR.add ratR.zero (ratR.mul (cfQ 0) ratR.one)) (ratR.mul (cfQ 1) (ratR.mul ratR.one x))) (ratR.neg (ratR.add (ratR.add ratR.zero (ratR.mul (cfQ 0) ratR.one)) (ratR.mul (cfQ 1) (ratR.mul ratR.one y))))
      rw [cf_one]
      generalize cfQ 0 = c
      lib_ring) (by
      show _ = ratR.mul d (ratR.add ratR.zero (ratR.mul ratR.one ratR.one))
      lib_ring) hd
  | N + 1 => by
    have a := ab_add ratR ratO _ _ _ _ (ex_lip x y b d hx hy hd N) (ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn (N + 2))) (pw_lip x y b d hx hy hd (N + 1)))
    refine ab_eq _ _ _ _ ?_ ?_ a
    · show _ = ratR.add (ratR.add (expR ratR cfQ (N + 1) x) (ratR.mul (cfQ (N + 2)) (pwR ratR x (N + 2)))) (ratR.neg (ratR.add (expR ratR cfQ (N + 1) y) (ratR.mul (cfQ (N + 2)) (pwR ratR y (N + 2)))))
      generalize expR ratR cfQ (N + 1) x = e
      generalize expR ratR cfQ (N + 1) y = e'
      generalize cfQ (N + 2) = c
      generalize pwR ratR x (N + 2) = p
      generalize pwR ratR y (N + 2) = q
      lib_ring
    · show _ = ratR.mul d (ratR.add (expR ratR cfQ N b) (ratR.mul (cfQ (N + 1)) (pwR ratR b (N + 1))))
      rw [← cf_step (N + 1)]
      generalize expR ratR cfQ N b = e
      generalize cN ratR (N + 1 + 1) = c
      generalize cfQ (N + 1 + 1) = c'
      generalize pwR ratR b (N + 1) = p
      lib_ring

/-! ## the partition functions -/

theorem act_lin (s : St) (σ : St → Nat × Nat → Q) (β : Q) (u : St → Nat → TwistGap.H4 Q) : Act s σ β u = ratR.mul β (Act s σ ratR.one u) :=
  ss_sc β _ _ (fun z => ss_sc β _ _ (fun p => by
    unfold pt
    lib_ring) _) _

/-- **the change of a partition function with the coupling** -/
theorem pf_lip (s : St) (F : List (Nat × Nat)) (B : Q) (hB : ratO.le ratR.zero B) : ∃ C, ratO.le ratR.zero C ∧ ∀ β β' d, ratO.le ratR.zero β → ratO.le ratR.zero β' → ratO.le β B → ratO.le β' B →
    ab ratR ratO (ratR.add β (ratR.neg β')) d → ∀ m, ratO.le (PF s F β m) (ratR.add (PF s F β' m) (ratR.mul d C)) := by
  have hσ : ∀ z p, ab ratR ratO (TwistBox.sg F z p) ratR.one := fun z p => by
    unfold TwistBox.sg
    cases (TwistBox.inF p F && (Nat.beq (TwistBox.co z p.1) 0 && Nat.beq (TwistBox.co z p.2) 0)) with
    | true => exact TrBox.ab_neg _ _ (ab_self _ one_nn)
    | false => exact ab_self _ one_nn
  have k0 := kk_nn s
  have b0 := ratO.mul_nonneg _ _ hB k0
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif (ratR.mul B (KK s)) b0
  let D := ratR.add (expR ratR cfQ N1 (ratR.mul B (KK s))) (ratR.add ratR.one ratR.one)
  have D0 : ratO.le ratR.zero D := LimLe.add_nn _ _ (ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn N1 _ b0) (LimLe.add_nn _ _ one_nn one_nn)
  refine ⟨ratR.mul (KK s) D, ratO.mul_nonneg _ _ k0 D0, fun β β' d hβ hβ' h h' hd m => ?_⟩
  have d0 := ab_nn ratR ratO _ _ hd
  let T := ratR.mul d (ratR.mul (KK s) D)
  let Z := mpMul (mpC (cfQ (od m))) (Eh (YL 2 β' (Lg s (TwistBox.sg F))) (od m))
  have i : integN SU2 haarSU2 (nG s) (mpAdd Z (mpC T)) = ratR.add (PF s F β' m) T := by
    refine Eq.trans (i_ad _ Z (mpC T)) ?_
    exact congr (congrArg ratR.add (zn_int s (TwistBox.sg F) β' m).symm) (HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) T)
  show ratO.le (zn s (TwistBox.sg F) β m) (ratR.add (PF s F β' m) T)
  rw [zn_int]
  refine ratO.le_trans _ _ _ (int_mono (nG s) _ (mpAdd Z (mpC T)) (fun c hc uc => ?_)) (R2aAbs.leq ratR ratO _ _ i)
  have w : evC SU2.N (mpC T) c = T := evP_C _ T
  rw [HaarGenE.evC_add SU2, w, TrBox.ev_sc, TrBox.ev_sc, zg_val s _ β (od m) c hc uc, zg_val s _ β' (od m) c hc uc, TrBox.e_norm, TrBox.e_norm]
  have un : ∀ z μ, TwistGap.qn ratR (UnitAct.lq c (ix s z μ)) = ratR.one := fun z μ => UnitAct.lq_un c _ uc
  have a := act_ab s _ hσ β hβ _ un
  have a' := act_ab s _ hσ β' hβ' _ un
  have a1 := act_ab s _ hσ ratR.one one_nn _ un
  rw [ba_kk] at a a' a1
  rw [act_lin] at a a'
  rw [act_lin s _ β, act_lin s _ β']
  generalize Act s (TwistBox.sg F) ratR.one (fun z μ => UnitAct.lq c (ix s z μ)) = X at a a' a1 ⊢
  have mB : ∀ t, ratO.le t B → ratO.le (ratR.mul t (KK s)) (ratR.mul B (KK s)) := fun t ht =>
    ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ k0 ht) (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)))
  have dd' : ab ratR ratO (ratR.add (ratR.mul β X) (ratR.neg (ratR.mul β' X))) (ratR.mul d (KK s)) :=
    ab_eq _ _ _ _ (by lib_ring) (by lib_ring) (ab_mul2 _ _ _ _ hd a1)
  have L := (ex_lip _ _ _ _ (ab_le ratR ratO _ _ _ a (mB β h)) (ab_le ratR ratO _ _ _ a' (mB β' h')) dd' (2 * m + 1)).1
  have M := LimLe.le_mulr _ _ _ (ratO.mul_nonneg _ _ d0 k0) (h1 (2 * m + 1))
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ L M)) (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add (ratR.mul (ratR.mul d (KK s)) D) (ratR.neg (ratR.add (expR ratR cfQ (od m) (ratR.mul β X)) (ratR.neg (expR ratR cfQ (od m) (ratR.mul β' X))))) = ratR.add (ratR.add (expR ratR cfQ (od m) (ratR.mul β' X)) (ratR.mul d (ratR.mul (KK s) D))) (ratR.neg (expR ratR cfQ (od m) (ratR.mul β X)))
  generalize D = D'
  generalize expR ratR cfQ (od m) (ratR.mul β' X) = e'
  generalize expR ratR cfQ (od m) (ratR.mul β X) = e
  generalize KK s = k
  lib_ring

/-! ## couplings near a good one -/

/-- the numbers: A' ≤ A + η, B ≤ B' + η, A² ≤ c B, A ≤ M -/
theorem near_num (A A' B B' M η c c' : Q) (A0 : ratO.le ratR.zero A) (A0' : ratO.le ratR.zero A') (B1 : ratO.le ratR.one B') (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one) (c0 : ratO.le ratR.zero c)
    (cc : ratO.le (ratR.mul (ratR.add (ratR.add (ratR.add M M) ratR.one) c) η) (ratR.add c' (ratR.neg c))) (hA : ratO.le A' (ratR.add A η)) (hM : ratO.le A M) (hB : ratO.le B (ratR.add B' η)) :
    ratO.le (ratR.mul A' A') (ratR.add (ratR.mul c' B') (ratR.add (ratR.mul A A) (ratR.neg (ratR.mul c B)))) := by
  have u := UVRec.to_sub ratR ratO _ _ hA
  have p1 := ratO.mul_nonneg _ _ u (LimLe.add_nn _ _ A0' (LimLe.add_nn _ _ A0 η0))
  have p2 := ratO.mul_nonneg _ _ η0 (UVRec.to_sub ratR ratO _ _ hM)
  have p3 := ratO.mul_nonneg _ _ η0 (UVRec.to_sub ratR ratO _ _ η1)
  have p4 := ratO.mul_nonneg _ _ c0 (UVRec.to_sub ratR ratO _ _ hB)
  have p5 := UVRec.to_sub ratR ratO _ _ cc
  have M0 : ratO.le ratR.zero M := ratO.le_trans _ _ _ A0 hM
  have n0 : ratO.le ratR.zero (ratR.mul (ratR.add (ratR.add (ratR.add M M) ratR.one) c) η) := ratO.mul_nonneg _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ M0 M0) one_nn) c0) η0
  have p6 := ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ n0 cc) (UVRec.to_sub ratR ratO _ _ B1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ p1 p2) p2) p3) p4) p5) p6) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem near_le (A A' B B' : Sq) (c c' : Q) (pw : ∀ m, ratO.le (ratR.mul (A' m) (A' m)) (ratR.add (ratR.mul c' (B' m)) (ratR.add (ratR.mul (A m) (A m)) (ratR.neg (ratR.mul c (B m))))))
    (st : Le (ClosedStep.sq A) (cm c B)) : Le (ClosedStep.sq A') (cm c' B') := by
  have r2 := le_add _ _ _ _ (le_add _ _ _ _ (le_of _ _ pw) st) (le_ref (fun m => ratR.neg (ratR.add (ratR.mul (A m) (A m)) (ratR.zero))))
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) r2
  · unfold ClosedStep.sq
    lib_ring
  · unfold cm
    lib_ring

/-- the choice of the constants -/
theorem consts (C1 C2 M : Q) (C10 : ratO.le ratR.zero C1) (C20 : ratO.le ratR.zero C2) (M0 : ratO.le ratR.zero M) :
    ∃ δ η, Pos ratR ratO δ ∧ ratO.le δ ratR.one ∧ ratO.le ratR.zero η ∧ ratO.le η ratR.one ∧ ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) δ) C1) η ∧
      ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) δ) C2) η ∧ ratO.le (ratR.mul (ratR.add (ratR.add (ratR.add M M) ratR.one) (l 10100)) η) (ratR.add (l 10170) (ratR.neg (l 10100))) := by
  have t2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := LimLe.add_nn _ _ one_nn one_nn
  have c0 : ratO.le ratR.zero (l 10100) := le_dec .z (.l 10100) (by decide +kernel)
  have l7 : ratO.le (l 70) ratR.one := le_dec (.l 70) .o (by decide +kernel)
  have l70 : ratO.le (l 70) (ratR.add (l 10170) (ratR.neg (l 10100))) := le_dec (.l 70) (.add (.l 10170) (.neg (.l 10100))) (by decide +kernel)
  have p7 : Pos ratR ratO (l 70) := pos_of (l 70) (l 10000000) (le_dec .z (.l 70) (by decide +kernel)) (le_dec .o (.mul (.l 10000000) (.l 70)) (by decide +kernel))
  have u0 := LimLe.add_nn _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ M0 M0) one_nn) c0
  generalize ratR.add (ratR.add (ratR.add M M) ratR.one) (l 10100) = U at u0 ⊢
  generalize ratR.add (l 10170) (ratR.neg (l 10100)) = w at l70 ⊢
  generalize l 70 = z at l7 l70 p7
  have v0 := LimLe.add_nn _ _ C10 C20
  have w0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t2 v0) (LimLe.add_nn _ _ u0 one_nn)
  obtain ⟨δ, hδ, eδ⟩ := part (ratR.add ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add C1 C2)) (ratR.add U ratR.one))) z (pos_add _ _ one_pos w0) p7
  have η0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add C1 C2)) δ) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t2 v0) hδ.1
  have dn0 := ratO.mul_nonneg _ _ t2 hδ.1
  have q1 : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) δ) C1) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add C1 C2)) δ) := by
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ dn0 C20) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  have q2 : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) δ) C2) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add C1 C2)) δ) := by
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ dn0 C10) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  have hs : ratR.add δ (ratR.add (ratR.mul U (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add C1 C2)) δ)) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add C1 C2)) δ)) = z := by
    rw [← eδ]
    lib_ring
  generalize ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add C1 C2)) δ = η at η0 q1 q2 hs
  have uη := ratO.mul_nonneg _ _ u0 η0
  have hz := R2aAbs.leq ratR ratO _ _ hs
  exact ⟨δ, η, hδ, ratO.le_trans _ _ _ (le_l _ _ (LimLe.add_nn _ _ uη η0)) (ratO.le_trans _ _ _ hz l7), η0,
    ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (le_r _ _ uη) (le_r _ _ hδ.1)) (ratO.le_trans _ _ _ hz l7), q1, q2,
    ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (le_l _ _ η0) (le_r _ _ hδ.1)) hz) l70⟩

/-- the couplings -/
theorem coup (g g' δ : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le δ ratR.one) (h : ab ratR ratO (ratR.add g' (ratR.neg g)) δ) :
    ratO.le (b2 g') (ratR.add (b2 g) (ratR.add ratR.one ratR.one)) ∧ ab ratR ratO (ratR.add (b2 g') (ratR.neg (b2 g))) (ratR.mul (ratR.add ratR.one ratR.one) δ) ∧
      ab ratR ratO (ratR.add (b2 g) (ratR.neg (b2 g'))) (ratR.mul (ratR.add ratR.one ratR.one) δ) := by
  have t2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := LimLe.add_nn _ _ one_nn one_nn
  have a := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ h.1 δ1)
  have d1 : ab ratR ratO (ratR.add (b2 g') (ratR.neg (b2 g))) (ratR.mul (ratR.add ratR.one ratR.one) δ) :=
    ab_eq _ _ _ _ (by
      unfold b2
      lib_ring) rfl (ab_mul2 _ _ _ _ (ab_self _ t2) h)
  refine ⟨?_, d1, ab_eq _ _ _ _ (by lib_ring) rfl (TrBox.ab_neg _ _ d1)⟩
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a a) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold b2
  lib_ring

/-- the inequality of a loss is stable, with a slightly larger constant -/
theorem box_open (x1 x2 : St) (H : Big x1) (S : Big x2) (g : Q) (hg : ratO.le ratR.zero g) (st : Le (ClosedStep.sq (PF x1 F0 (b2 g))) (cm (l 10100) (PF x2 F0 (b2 g)))) :
    ∃ δ, Pos ratR ratO δ ∧ ∀ g', ratO.le ratR.zero g' → ab ratR ratO (ratR.add g' (ratR.neg g)) δ → Le (ClosedStep.sq (PF x1 F0 (b2 g'))) (cm (l 10170) (PF x2 F0 (b2 g'))) := by
  have hb := b2_nn g hg
  have t2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := LimLe.add_nn _ _ one_nn one_nn
  have B0 := LimLe.add_nn _ _ hb t2
  obtain ⟨C1, C10, L1⟩ := pf_lip x1 F0 _ B0
  obtain ⟨C2, C20, L2⟩ := pf_lip x2 F0 _ B0
  obtain ⟨M, M0, hM⟩ := (pf_nb _ H F0 (b2 g) hb).bd
  obtain ⟨δ, η, hδ, δ1, η0, η1, q1, q2, cc⟩ := consts C1 C2 M C10 C20 M0
  refine ⟨δ, hδ, fun g' hg' hgg => ?_⟩
  have hb' := b2_nn g' hg'
  obtain ⟨g2, d1, d2⟩ := coup g g' δ hδ.1 δ1 hgg
  have g1 := le_l (b2 g) _ t2
  have c0 : ratO.le ratR.zero (l 10100) := le_dec .z (.l 10100) (by decide +kernel)
  have z1 := zn_low _ H (TwistBox.sg F0) (b2 g)
  have z2 := zn_low _ H (TwistBox.sg F0) (b2 g')
  have z3 := zn_low _ S (TwistBox.sg F0) (b2 g')
  have y1 := fun m => L1 _ _ _ hb' hb g2 g1 d1 m
  have y2 := fun m => L2 _ _ _ hb hb' g1 g2 d2 m
  change ∀ m, ratO.le ratR.one (PF x1 F0 (b2 g) m) at z1
  change ∀ m, ratO.le ratR.one (PF x1 F0 (b2 g') m) at z2
  change ∀ m, ratO.le ratR.one (PF x2 F0 (b2 g') m) at z3
  generalize PF x1 F0 (b2 g) = A at st hM z1 y1
  generalize PF x1 F0 (b2 g') = A' at z2 y1 ⊢
  generalize PF x2 F0 (b2 g) = B at st y2
  generalize PF x2 F0 (b2 g') = B' at z3 y2 ⊢
  exact near_le A A' B B' _ _ (fun m => near_num (A m) (A' m) (B m) (B' m) M η _ _ (nn_ge _ (z1 m)) (nn_ge _ (z2 m)) (z3 m) η0 η1 c0 cc
    (ratO.le_trans _ _ _ (y1 m) (ratO.add_le_add _ _ _ _ (ratO.le_refl _) q1)) (hM m).1 (ratO.le_trans _ _ _ (y2 m) (ratO.add_le_add _ _ _ _ (ratO.le_refl _) q2))) st

/-- **One holds near a coupling at which it holds, at a larger scale** -/
theorem one_open (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : One g n) : ∃ δ, Pos ratR ratO δ ∧ ∀ g', ratO.le ratR.zero g' → ab ratR ratO (ratR.add g' (ratR.neg g)) δ → One g' (ClosedCyc.dn n 5) :=
  box_open _ _ ⟨hd_big _, sd_big _, sd_big _, sd_big _⟩ ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ g hg (one_cube g hg n h).l0

end ClosedOpen

#print axioms ClosedOpen.one_cube
#print axioms ClosedOpen.one_prop
#print axioms ClosedOpen.ex_lip
#print axioms ClosedOpen.pf_lip
#print axioms ClosedOpen.one_open
