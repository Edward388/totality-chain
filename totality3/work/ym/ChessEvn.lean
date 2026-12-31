/-
  ym/ChessEvn — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14k): the insertions of defects at even orders of truncation.
    qe       the insertion qd of ym/DefSwap with the exponential truncated at the even order 2m + 2
    qe_cl    qd and qe have the same limit
    qe_nn    qe is not negative at any order;  qe_lo  without insertion it is at least 1;  qe_bd  it is bounded
    ch_qe    so a chessboard inequality ym/ChessChn.Ch for qd is one for qe, and these can be combined
  The lists of the four directions are not treated here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessChn

namespace ChessEvn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer SliceTwist LatKer Recode BoxKer StepAct Unroll TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistGap UnitAct IntStar
open TwistBox (St inc inc_lt rg rg_lt pls YL)
open RadMom (ab ab_add)
open ExpProdE (prodR sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nx InS nG ix C4 ccast Act pl pt act_ext lq_eq zg_val Lg)
open PlaqMean (lk re4_cg em ec)
open YMChain (Pos)
open BoxDbl (b2 Vm)
open StepIns (tw tw_val)
open TrIns (int_w cf_st pw_ab sum_ab p3 p6)
open TimeIns (tz tz_lt step_box p_mem pr_xt cat3 fe_no tr_rt)
open MultiIns (kg kg_dom Pc kq_ins)
open OpPow (Dom)
open GBox (stG)
open GSeq (int_ab ab_exp)
open ObsSwap (Oz OkS)
open DefSwap (qd vD pD pd_val vd_nn)
open BoxIns
open ChessBox (bq_bd hp_ps pm)
open ChessChn (N0 Ch)

section
variable (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the insertion at the even order -/
def qe (l : Oz) : Sq := fun q => integN SU2 haarSU2 (nG (bx L n)) (mpMul (mpC (cfQ (od q))) (mpMul (pD (bx L n) (sg4 L σ (fun _ => no)) l) (Eh (YL 2 (b2 g) (Lg (bx L n) (sg4 L σ (fun _ => no)))) (od q))))

/-- with a factor O -/
def be (O : MP) : Sq := fun q => integN SU2 haarSU2 (nG (bx L n)) (mpMul (mpC (cfQ (od q))) (mpMul O (Eh (YL 2 (b2 g) (Lg (bx L n) (sg4 L σ (fun _ => no)))) (od q))))

theorem qe_val (q : Nat) (l : Oz) (hl : OkS (bx L n) l) (c : Cf) (hc : c.length = nG (bx L n)) (uc : UC c) :
    evC SU2.N (mpMul (mpC (cfQ (od q))) (mpMul (pD (bx L n) (sg4 L σ (fun _ => no)) l) (Eh (YL 2 (b2 g) (Lg (bx L n) (sg4 L σ (fun _ => no)))) (od q)))) c =
      ratR.mul (cfQ (od q)) (ratR.mul (vD (bx L n) (sg4 L σ (fun _ => no)) (fun z μ => lq c (ix (bx L n) z μ)) l) (PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q))) := by
  rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c hc uc, pd_val (bx L n) _ c hc uc l hl]

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

include hσ in
/-- **no negative values** -/
theorem qe_nn (l : Oz) (hl : OkS (bx L n) l) : N0 (qe L n g σ l) := fun q => int_pos _ _ (fun c hc uc => by
  rw [qe_val L n g σ q l hl c hc uc]
  exact ratO.mul_nonneg _ _ (ExpRat.cfQ_nn _) (ratO.mul_nonneg _ _ (vd_nn (bx L n) _ (BoxDbl.sg4_ab L σ hσ (fun _ => no)) _ (fun _ _ => lq_un c _ uc) l)
    (ratO.le_trans _ _ _ one_nn (BoxIter.e_low _ q))))

/-- without insertion it is the partition function -/
theorem qe_nil (q : Nat) : qe L n g σ [] q = zn (bx L n) (sg4 L σ (fun _ => no)) (b2 g) q := by
  rw [zn_int]
  exact int_eq _ _ _ (fun c hc uc => by
    show evC SU2.N (mpMul (mpC _) (mpMul (mpC ratR.one) _)) c = _
    rw [em, em, em, ec, ec, ratR.one_mul])

include hg hσ in
/-- **the same limit, with a factor** -/
theorem be_cl (F : Nat → MP) (O : MP) (vj : (St → Nat → H4 Q) → Nat → Q) (vo : (St → Nat → H4 Q) → Q) (hF : Fac L n F O vj vo) : Eq2 (bq L n g σ O) (be L n g σ O) := fun δ hδ => by
  have hs := BoxDbl.sg4_ab L σ hσ (fun _ => no)
  have hβ := BoxDbl.b2_nn g hg
  have pb : ∀ (u : St → Nat → H4 Q), (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ (z : St) (p : Nat × Nat), ab ratR ratO (pt (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u z p) (ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) :=
    fun u hu z p => ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ hβ) (hs z p)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))
  let X : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) pls) (stG (bx L n))
  have xb : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u) X := fun u hu =>
    ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ => pb u hu z p))
  have X0 : ratO.le ratR.zero X := RadMom.ab_nn ratR ratO _ _ (xb (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => RectStokes.qo_un ratR))
  obtain ⟨N1, h1⟩ := ExpSmall.tail_small X δ (to_nn _ X0) (to_nn δ hδ.1) hδ.2
  refine ⟨N1, fun i => ?_⟩
  have t1 : ratO.le (ratR.mul (cfQ (od (N1 + i))) (pwR ratR X (od (N1 + i)))) δ := by
    have a := (h1 (N1 + (i + i) + 2)).2
    rw [show N1 + (N1 + (i + i) + 2) = od (N1 + i) by
      show _ = 2 * (N1 + i) + 2
      lib_nat, ExpRat.et_eq] at a
    exact a
  generalize N1 + i = q at t1 ⊢
  refine int_w (nG (bx L n)) _ _ (fun c => vo (fun z μ => lq c (ix (bx L n) z μ))) (fun c => expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ)))) (fun c => expR ratR cfQ (od q) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ)))) δ
    (fun c _ uc => hF.bd _ (fun _ _ => lq_un c _ uc)) (fun c _ uc => ?_) (fun c hc uc => ?_) (fun c hc uc => ?_)
  · have p := RadMom.ab_le ratR ratO _ _ _ (ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn (od q))) (pw_ab _ _ (xb (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc)) (od q))) t1
    have l' : expR ratR cfQ (od q) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) = ratR.add (expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ)))) (ratR.mul (cfQ (od q)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q))) := rfl
    show ab ratR ratO (ratR.add (expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ)))) (ratR.neg (expR ratR cfQ (od q) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ)))))) δ
    rw [l']
    have p' := TrBox.ab_neg _ _ p
    revert p'
    generalize ratR.mul (cfQ (od q)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q)) = a
    generalize expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) = b
    intro p'
    rw [show ratR.add b (ratR.neg (ratR.add b a)) = ratR.neg a by lib_ring]
    exact p'
  · unfold bI
    rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c hc uc, hF.box c hc uc, show ratR.mul (cfQ (od q)) (cN ratR (od q)) = cfQ (2 * q + 1) from cf_st (2 * q + 1), ← e_norm]
    generalize cfQ (2 * q + 1) = x1
    generalize vo (fun z μ => lq c (ix (bx L n) z μ)) = x2
    generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (2 * q + 1) = x3
    lib_ring
  · rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c hc uc, hF.box c hc uc, ← e_norm]
    generalize cfQ (od q) = x1
    generalize vo (fun z μ => lq c (ix (bx L n) z μ)) = x2
    generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q) = x3
    lib_ring

theorem k_e (h : Q) (l : Oz) (hl : OkS (bx L n) l) (q : Nat) : be L n g σ (Oh L n σ h l) q = ratR.mul (hp h l) (qe L n g σ l q) := by
  unfold be qe
  refine Eq.trans (int_eq _ _ _ (fun c hc uc => ?_)) (HaarGenE.integN_smul SU2 haarSU2 _ (hp h l) _)
  rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c hc uc, oh_val L n σ h c hc uc l hl, vH_vD, em (mpC (hp h l)), ec, qe_val L n g σ q l hl c hc uc]
  generalize cfQ (od q) = a
  generalize hp h l = b
  generalize vD (bx L n) (sg4 L σ (fun _ => no)) (fun z μ => lq c (ix (bx L n) z μ)) l = d
  generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q) = f
  lib_ring

theorem ab_can (c x δ : Q) (hc : Pos ratR ratO c) (h : ab ratR ratO (ratR.mul c x) (ratR.mul c δ)) : ab ratR ratO x δ :=
  ⟨ChessWord.can c _ _ hc h.1, ChessWord.can c _ _ hc (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h.2)⟩

include hg hσ in
/-- **the same limit** -/
theorem qe_cl (l : Oz) (hl : OkS (bx L n) l) : Eq2 (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) l) (qe L n g σ l) := fun δ hδ => by
  obtain ⟨h, hh, h2⟩ := half ratR.one LimLe.one_pos
  have p := hp_ps h hh l
  obtain ⟨m, hm⟩ := be_cl L n g σ hg hσ _ _ _ _ (fac L n σ h hh.1 h2 hσ l hl) (ratR.mul (hp h l) δ) (pm _ _ p hδ)
  refine ⟨m, fun i => ab_can (hp h l) _ _ p ?_⟩
  have a := hm i
  rw [k_d L n σ h g l hl, k_e L n g σ h l hl] at a
  revert a
  generalize qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) l (m + i) = x
  generalize qe L n g σ l (m + i) = y
  generalize hp h l = z
  intro a
  rw [show ratR.mul z (ratR.add x (ratR.neg y)) = ratR.add (ratR.mul z x) (ratR.neg (ratR.mul z y)) by lib_ring]
  exact a

include hg hσ in
/-- **bounded** -/
theorem qd_bd (l : Oz) (hl : OkS (bx L n) l) : Bd (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) l) := by
  obtain ⟨h, hh, h2⟩ := half ratR.one LimLe.one_pos
  have p := hp_ps h hh l
  obtain ⟨B, B0, hB⟩ := bq_bd L n g σ hg hσ _ _ _ _ (fac L n σ h hh.1 h2 hσ l hl)
  obtain ⟨C, hC, e⟩ := part (hp h l) (ratR.add ratR.one B) p (pos_add _ _ LimLe.one_pos B0)
  refine ⟨C, hC.1, fun q => ab_can (hp h l) _ _ p ?_⟩
  have a := hB q
  rw [k_d L n σ h g l hl] at a
  rw [e]
  refine RadMom.ab_le ratR ratO _ _ _ a ?_
  apply UVRec.of_sub ratR ratO
  exact ratO.le_trans _ _ _ one_nn (R2aAbs.leq ratR ratO _ _ (by lib_ring))

include hg hσ in
theorem qe_bd (l : Oz) (hl : OkS (bx L n) l) : Bd (qe L n g σ l) := by
  obtain ⟨h, hh, h2⟩ := half ratR.one LimLe.one_pos
  have p := hp_ps h hh l
  have hF := fac L n σ h hh.1 h2 hσ l hl
  have hs := BoxDbl.sg4_ab L σ hσ (fun _ => no)
  have hβ := BoxDbl.b2_nn g hg
  have pb : ∀ (u : St → Nat → H4 Q), (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ (z : St) (p : Nat × Nat), ab ratR ratO (pt (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u z p) (ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) :=
    fun u hu z p => ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ hβ) (hs z p)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))
  let X : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) pls) (stG (bx L n))
  have xb : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u) X := fun u hu =>
    ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ => pb u hu z p))
  have X0 : ratO.le ratR.zero X := RadMom.ab_nn ratR ratO _ _ (xb (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => RectStokes.qo_un ratR))
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif X X0
  have u : ∀ q, ab ratR ratO (be L n g σ (Oh L n σ h l) q) (ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one)) := fun q => by
    refine int_ab _ _ _ (fun c hc uc => ?_)
    rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c hc uc, hF.box c hc uc]
    have a := ab_mul2 _ _ _ _ (hF.bd (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc))
      (RadMom.ab_le ratR ratO _ _ _ (ab_exp (od q) _ _ (xb (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc))) (h1 (od q)))
    rw [← e_norm] at a
    generalize ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one) = b at a ⊢
    generalize cfQ (od q) = x1 at a ⊢
    generalize vH L n σ h (fun z μ => lq c (ix (bx L n) z μ)) l = x2 at a ⊢
    generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q) = x3 at a ⊢
    rw [show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3) by lib_ring, show b = ratR.mul ratR.one b from (ratR.one_mul b).symm]
    exact a
  have B0 := RadMom.ab_nn ratR ratO _ _ (u 0)
  revert u B0
  generalize ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one) = B
  intro u B0
  obtain ⟨C, hC, e⟩ := part (hp h l) (ratR.add ratR.one B) p (pos_add _ _ LimLe.one_pos B0)
  refine ⟨C, hC.1, fun q => ab_can (hp h l) _ _ p ?_⟩
  have a := u q
  rw [k_e L n g σ h l hl] at a
  rw [e]
  refine RadMom.ab_le ratR ratO _ _ _ a ?_
  apply UVRec.of_sub ratR ratO
  exact ratO.le_trans _ _ _ one_nn (R2aAbs.leq ratR ratO _ _ (by lib_ring))

include hg hσ in
/-- **a chessboard inequality at even orders** -/
theorem ch_qe (l l' : Oz) (hl : OkS (bx L n) l) (hl' : OkS (bx L n) l') (k : Nat) (h : Ch (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) l) (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) l') (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) []) k) :
    Ch (qe L n g σ l) (qe L n g σ l') (qe L n g σ []) k := by
  have o0 : OkS (bx L n) [] := fun _ h => nomatch h
  have cl := qe_cl L n g σ hg hσ
  have bd := qd_bd L n g σ hg hσ
  have be' := qe_bd L n g σ hg hσ
  exact le_tran _ _ _ (eq_ge _ _ (mul_cl _ _ _ _ (ChessBox.sq_cl _ _ (cl l hl) (be' l hl) k) (cl [] o0) (ChessBox.sq_bd _ (be' l hl) k) (be' [] o0)))
    (le_tran _ _ _ h (eq_le _ _ (mul_cl _ _ _ _ (cl l' hl') (ChessBox.sq_cl _ _ (cl [] o0) (be' [] o0) k) (be' l' hl') (ChessBox.sq_bd _ (be' [] o0) k))))

theorem qe_lo (hs : Big (bx L n)) (q : Nat) : ratO.le ratR.one (qe L n g σ [] q) := by
  rw [qe_nil]
  exact zn_low (bx L n) hs _ _ q
end

end ChessEvn
#print axioms ChessEvn.qe_val
#print axioms ChessEvn.qe_nn
#print axioms ChessEvn.qe_nil
#print axioms ChessEvn.be_cl
#print axioms ChessEvn.k_e
#print axioms ChessEvn.ab_can
#print axioms ChessEvn.qe_cl
#print axioms ChessEvn.qd_bd
#print axioms ChessEvn.qe_bd
#print axioms ChessEvn.ch_qe
#print axioms ChessEvn.qe_lo
