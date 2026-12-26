/-
  ym/StartSq — T45, CL1-b3, step 4b, route 3, step 3-5b1g, path 1: the loss of second order with the mean square of the action.
    ex_sq     2 E_N(x) ≤ 2 + 2 x + 3 x² for |x| ≤ 2, N ≥ 2, E_N the truncated exponential
    zn_sq     **2 zn ≤ 2 + 3 β² K(s) when β K(s) ≤ 2**, K(s) the number of plaquettes, for a box with sides at least 2 and all signs
    one_sq    One (ym/ClosedOne) from β K ≤ 2 and 3 β² K ≤ 158/10000, K = K(N/2, N, N, N)
    beta400   **ratS (7 + j) β ≥ 99/100 for all j and all 0 ≤ β ≤ 1/400**, in the limit of the order of truncation
  The bound of |S| is still β K, so for a larger first box the condition β K ≤ 2 is the restrictive one.
  Lean 4 core only, no axioms.
-/
import ym.PlaqOrth

namespace StartSq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut LatKer TrunProd LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc StartSmall StartMean PlaqOrth
open TwistBox (St YL pls)
open RadMom (ab ab_le ab_nn)
open ExpProdE (expR sumR)
open ExpRat (cfQ)
open LinkIntegral (pwR)
open SU2Char (cN)

/-! ## the exponential -/

def tw : Q := ratR.add ratR.one ratR.one

theorem tw_nn : ratO.le ratR.zero tw := LimLe.add_nn _ _ one_nn one_nn

theorem cf_two : ratR.mul tw (cfQ 2) = ratR.one := by decide +kernel

/-- 3 c(j + 3) ≤ c(j + 2) -/
theorem cf_third (j : Nat) : ratO.le (ratR.mul (ratR.add tw ratR.one) (cfQ (j + 3))) (cfQ (j + 2)) := by
  have a := fc_cf (j + 2)
  have b : ratR.mul (ratR.mul (cN ratR (j + 3)) (fc (j + 2))) (cfQ (j + 3)) = ratR.one := fc_cf (j + 3)
  have c := B2Box.cN_nn ratR ratO one_nn j
  have d := ExpRat.cfQ_nn (j + 3)
  have e : cfQ (j + 2) = ratR.mul (cN ratR (j + 3)) (cfQ (j + 3)) := by
    refine Eq.trans (b := ratR.mul (cfQ (j + 2)) (ratR.mul (ratR.mul (cN ratR (j + 3)) (fc (j + 2))) (cfQ (j + 3)))) ?_ ?_
    · rw [b]
      lib_ring
    · refine Eq.trans (b := ratR.mul (ratR.mul (fc (j + 2)) (cfQ (j + 2))) (ratR.mul (cN ratR (j + 3)) (cfQ (j + 3)))) (by lib_ring) ?_
      rw [a]
      exact ratR.one_mul _
  rw [e]
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ c d) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (cN ratR j)))) (cfQ (j + 3))) (ratR.neg (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) ratR.one) (cfQ (j + 3))))
  generalize cfQ (j + 3) = u
  generalize cN ratR j = v
  lib_ring

/-- the coefficients after x² at |x| = 2 -/
def ak (k : Nat) : Q := ratR.mul (cfQ (k + 2)) (pwR ratR tw k)

theorem ak_nn (k : Nat) : ratO.le ratR.zero (ak k) := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn _) (pw_nn tw tw_nn k)

theorem sq_sum : ∀ M, ratO.le (ratR.add (ratR.mul tw (sumR ratR ak (M + 1))) (ratR.mul (ratR.mul tw tw) (ak M))) (ratR.add tw ratR.one)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.mul tw (ratR.add ratR.zero (ratR.mul (cfQ 2) ratR.one))) (ratR.mul (ratR.mul tw tw) (ratR.mul (cfQ 2) ratR.one)) = ratR.add tw ratR.one
    refine Eq.trans (b := ratR.add (ratR.mul tw (cfQ 2)) (ratR.mul tw (ratR.mul tw (cfQ 2)))) (by lib_ring) ?_
    rw [cf_two]
    unfold tw
    lib_ring)
  | M + 1 => by
    have a := UVRec.to_sub ratR ratO _ _ (sq_sum M)
    have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ tw_nn tw_nn) (pw_nn tw tw_nn M)) (UVRec.to_sub ratR ratO _ _ (cf_third M))
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    show ratR.add (ratR.add (ratR.add tw ratR.one) (ratR.neg (ratR.add (ratR.mul tw (sumR ratR ak (M + 1))) (ratR.mul (ratR.mul tw tw) (ratR.mul (cfQ (M + 2)) (pwR ratR tw M)))))) _
      = ratR.add (ratR.add tw ratR.one) (ratR.neg (ratR.add (ratR.mul tw (ratR.add (sumR ratR ak (M + 1)) (ratR.mul (cfQ (M + 3)) (ratR.mul (pwR ratR tw M) tw)))) (ratR.mul (ratR.mul tw tw) (ratR.mul (cfQ (M + 3)) (ratR.mul (pwR ratR tw M) tw)))))
    generalize sumR ratR ak (M + 1) = s
    generalize cfQ (M + 3) = c3
    generalize cfQ (M + 2) = c2
    generalize pwR ratR tw M = p
    unfold tw
    lib_ring

theorem ex_ak (x : Q) (h : ab ratR ratO x tw) : ∀ M, ratO.le (expR ratR cfQ (M + 2) x) (ratR.add (ratR.add ratR.one x) (ratR.mul (ratR.mul x x) (sumR ratR ak (M + 1))))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.add (ratR.add ratR.zero (ratR.mul (cfQ 0) ratR.one)) (ratR.mul (cfQ 1) (ratR.mul ratR.one x))) (ratR.mul (cfQ 2) (ratR.mul (ratR.mul ratR.one x) x))
      = ratR.add (ratR.add ratR.one x) (ratR.mul (ratR.mul x x) (ratR.add ratR.zero (ratR.mul (cfQ 2) ratR.one)))
    rw [cf_one, show cfQ 0 = ratR.one from rfl]
    generalize cfQ 2 = c
    lib_ring)
  | M + 1 => by
    have a := UVRec.to_sub ratR ratO _ _ (ex_ak x h M)
    have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ExpRat.cfQ_nn (M + 3)) (SphPos.sq0 x)) (UVRec.to_sub ratR ratO _ _ (ab_pw x tw h (M + 1)).1)
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.add (ratR.add (ratR.add ratR.one x) (ratR.mul (ratR.mul x x) (ratR.add (sumR ratR ak (M + 1)) (ratR.mul (cfQ (M + 3)) (pwR ratR tw (M + 1))))))
      (ratR.neg (ratR.add (expR ratR cfQ (M + 2) x) (ratR.mul (cfQ (M + 3)) (ratR.mul (ratR.mul (pwR ratR x (M + 1)) x) x))))
    generalize sumR ratR ak (M + 1) = s
    generalize cfQ (M + 3) = c
    generalize expR ratR cfQ (M + 2) x = e
    generalize pwR ratR x (M + 1) = p
    generalize pwR ratR tw (M + 1) = q
    lib_ring

/-- **2 E(x) ≤ 2 + 2 x + 3 x²** -/
theorem ex_sq (x : Q) (h : ab ratR ratO x tw) (M : Nat) :
    ratO.le (ratR.mul tw (expR ratR cfQ (M + 2) x)) (ratR.add (ratR.mul tw (ratR.add ratR.one x)) (ratR.mul (ratR.add tw ratR.one) (ratR.mul x x))) := by
  have a := ratO.mul_nonneg _ _ tw_nn (UVRec.to_sub ratR ratO _ _ (ex_ak x h M))
  have b := ratO.mul_nonneg _ _ (SphPos.sq0 x) (UVRec.to_sub ratR ratO _ _ (sq_sum M))
  have c := ratO.mul_nonneg _ _ (SphPos.sq0 x) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ tw_nn tw_nn) (ak_nn M))
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a b) c) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize sumR ratR ak (M + 1) = s
  generalize expR ratR cfQ (M + 2) x = e
  generalize ak M = q
  generalize tw = t
  lib_ring

/-! ## the partition functions -/

/-- **the upper bound with the mean square** -/
theorem zn_sq (s : St) (hs : Big s) (F : List (Nat × Nat)) (β : Q) (hβ : ratO.le ratR.zero β) (h : ratO.le (ratR.mul β (KK s)) tw) (m : Nat) :
    ratO.le (ratR.mul tw (PF s F β m)) (ratR.add tw (ratR.mul (ratR.add tw ratR.one) (ratR.mul (ratR.mul β β) (KK s)))) := by
  have hσ : ∀ z p, ab ratR ratO (TwistBox.sg F z p) ratR.one := fun z p => by
    unfold TwistBox.sg
    cases (TwistBox.inF p F && (Nat.beq (TwistBox.co z p.1) 0 && Nat.beq (TwistBox.co z p.2) 0)) with
    | true => exact TrBox.ab_neg _ _ (ab_self _ one_nn)
    | false => exact ab_self _ one_nn
  let Y := YL SU2.N β (Lg s (TwistBox.sg F))
  let R := mpAdd (mpC tw) (mpAdd (mpMul (mpC tw) Y) (mpMul (mpC (ratR.add tw ratR.one)) (mpMul Y Y)))
  have k3 : ratO.le ratR.zero (ratR.add tw ratR.one) := LimLe.add_nn _ _ tw_nn one_nn
  have i : integN SU2 haarSU2 (nG s) R = ratR.add tw (ratR.mul (ratR.add tw ratR.one) (integN SU2 haarSU2 (nG s) (mpMul Y Y))) := by
    show integN SU2 haarSU2 (nG s) (mpAdd (mpC tw) (mpAdd (mpMul (mpC tw) Y) (mpMul (mpC (ratR.add tw ratR.one)) (mpMul Y Y)))) = _
    rw [i_ad, i_ad, i_sm, i_sm, int_Lg s hs (TwistBox.sg F) β, show integN SU2 haarSU2 (nG s) (mpC tw) = tw from HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) tw]
    generalize integN SU2 haarSU2 (nG s) (mpMul Y Y) = x
    generalize tw = t
    lib_ring
  have j : integN SU2 haarSU2 (nG s) (mpMul (mpC tw) (mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s (TwistBox.sg F))) (od m)))) = ratR.mul tw (PF s F β m) := by
    rw [i_sm]
    exact congrArg (ratR.mul tw) (zn_int s (TwistBox.sg F) β m).symm
  rw [← j]
  refine ratO.le_trans _ _ _ (int_mono (nG s) _ R (fun c hc uc => ?_)) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ i)
    (ratO.add_le_add _ _ _ _ (ratO.le_refl _) (LimLe.le_mulr _ _ _ k3 (act_sq s hs _ hσ β hβ))))
  have v : evP (valOf 8 c) Y = Act s (TwistBox.sg F) β (fun z μ => UnitAct.lq c (ix s z μ)) := by
    refine Eq.trans (yl_val β c uc (Lg s (TwistBox.sg F)) (fun e he => ?_)) (lg_sum s _ β (UnitAct.lq c))
    rw [hc]
    exact lg_lt s _ e he
  have l1 : evC SU2.N (mpMul (mpC tw) (mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s (TwistBox.sg F))) (od m)))) c = ratR.mul tw (expR ratR cfQ (od m) (evP (valOf 8 c) Y)) := by
    refine Eq.trans (LinkW.eM (valOf 8 c) _ _) ?_
    rw [evP_C]
    refine congrArg (ratR.mul tw) ?_
    refine Eq.trans (TrBox.ev_sc _ _ _) ?_
    rw [zg_val s _ β (od m) c hc uc, TrBox.e_norm, v]
  have l2 : evC SU2.N R c = ratR.add tw (ratR.add (ratR.mul tw (evP (valOf 8 c) Y)) (ratR.mul (ratR.add tw ratR.one) (ratR.mul (evP (valOf 8 c) Y) (evP (valOf 8 c) Y)))) := by
    show evP (valOf 8 c) (mpAdd (mpC tw) (mpAdd (mpMul (mpC tw) Y) (mpMul (mpC (ratR.add tw ratR.one)) (mpMul Y Y)))) = _
    rw [LinkW.eA, LinkW.eA, LinkW.eM, LinkW.eM, LinkW.eM, evP_C, evP_C]
  rw [l1, l2]
  have a := act_ab s _ hσ β hβ (fun z μ => UnitAct.lq c (ix s z μ)) (fun z μ => UnitAct.lq_un c _ uc)
  rw [ba_kk, ← v] at a
  refine ratO.le_trans _ _ _ (ex_sq _ (ab_le ratR ratO _ _ _ a h) (2 * m)) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize evP (valOf 8 c) Y = x
  generalize tw = t
  lib_ring

/-- **One from the mean square** -/
theorem one_sq (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : ratO.le (ratR.mul (b2 g) (KK (hd n, sd n, sd n, sd n))) tw)
    (h2 : ratO.le (ratR.mul (ratR.add tw ratR.one) (ratR.mul (ratR.mul (b2 g) (b2 g)) (KK (hd n, sd n, sd n, sd n)))) (l 158)) : ClosedOne.One g n := by
  have H : Big (hd n, sd n, sd n, sd n) := ⟨hd_big n, sd_big n, sd_big n, sd_big n⟩
  have S : Big (sd n, sd n, sd n, sd n) := ⟨sd_big n, sd_big n, sd_big n, sd_big n⟩
  refine le_of _ _ (fun m => ?_)
  have a0 := nn_ge _ (zn_low _ H (TwistBox.sg F0) (b2 g) m)
  have z1 := zn_low _ S (TwistBox.sg F0) (b2 g) m
  have k5 : ratO.le ratR.zero (l 5000) := le_dec .z (.l 5000) (by decide +kernel)
  have q0 : ratO.le (ratR.mul (l 5000) (ratR.add tw (l 158))) (l 10079) := le_dec (.mul (.l 5000) (.add (.add .o .o) (.l 158))) (.l 10079) (by decide +kernel)
  have q1 : ratO.le ratR.one (ratR.mul (l 5000) tw) := le_dec .o (.mul (.l 5000) (.add .o .o)) (by decide +kernel)
  have b := ratO.mul_nonneg _ _ k5 (UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ (zn_sq _ H F0 _ (b2_nn g hg) h m) (ratO.add_le_add _ _ _ _ (ratO.le_refl tw) h2)))
  have b' := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ q1) a0
  have a : ratO.le (PF (hd n, sd n, sd n, sd n) F0 (b2 g) m) (l 10079) := by
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ b b') (UVRec.to_sub ratR ratO _ _ q0)) (R2aAbs.leq ratR ratO _ _ ?_)
    show ratR.add (ratR.add _ (ratR.mul _ (PF (hd n, sd n, sd n, sd n) F0 (b2 g) m))) _ = _
    generalize PF (hd n, sd n, sd n, sd n) F0 (b2 g) m = x
    generalize l 5000 = u
    generalize l 158 = v
    generalize l 10079 = w
    generalize tw = t
    lib_ring
  have c0 : ratO.le ratR.zero (l 10079) := le_dec .z (.l 10079) (by decide +kernel)
  have d0 : ratO.le ratR.zero (l 10170) := le_dec .z (.l 10170) (by decide +kernel)
  have q : ratO.le (ratR.mul (l 10079) (l 10079)) (ratR.mul (l 10170) ratR.one) := le_dec (.mul (.l 10079) (.l 10079)) (.mul (.l 10170) .o) (by decide +kernel)
  exact ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ a0 a) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))
    (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ c0 a) (ratO.le_trans _ _ _ q (LimLe.le_mulr _ _ _ d0 z1))))

/-- One for the box with sides 4 -/
theorem one400 (g : Q) (hg : ratO.le ratR.zero g) (h : ratO.le (b2 g) (l 25)) : ClosedOne.One g 0 := by
  have hb := b2_nn g hg
  have k0 : ratO.le ratR.zero (l 7680000) := le_dec .z (.l 7680000) (by decide +kernel)
  have c0 : ratO.le ratR.zero (l 25) := le_dec .z (.l 25) (by decide +kernel)
  have k3 : ratO.le ratR.zero (ratR.add tw ratR.one) := LimLe.add_nn _ _ tw_nn one_nn
  have x1 : ratO.le (ratR.mul (b2 g) (KK (hd 0, sd 0, sd 0, sd 0))) (ratR.mul (l 25) (l 7680000)) :=
    ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ hb kk4) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))
      (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ k0 h) (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))))
  have x0 : ratO.le ratR.zero (ratR.mul (l 25) (l 7680000)) := ratO.mul_nonneg _ _ c0 k0
  have x2 : ratO.le (ratR.mul (ratR.mul (b2 g) (b2 g)) (KK (hd 0, sd 0, sd 0, sd 0))) (ratR.mul (ratR.mul (l 25) (l 7680000)) (l 25)) :=
    ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _)) (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ hb x1)
      (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (LimLe.le_mulr _ _ _ x0 h)))
  refine one_sq g hg 0 (ratO.le_trans _ _ _ x1 ?_) (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ k3 x2) ?_)
  · exact le_dec (.mul (.l 25) (.l 7680000)) (.add .o .o) (by decide +kernel)
  · exact le_dec (.mul (.add (.add .o .o) .o) (.mul (.mul (.l 25) (.l 7680000)) (.l 25))) (.l 158) (by decide +kernel)

/-- **all couplings β ≤ 1/400** -/
theorem beta400 (g : Q) (hg : ratO.le ratR.zero g) (h : ratO.le (b2 g) (l 25)) (j : Nat) :
    Le (fun _ => l 9900) (fun m => TwistRat.ratS (2 + 5 + j) (b2 g) (od m)) :=
  ClosedOne.one_all g hg 2 0 rfl (one400 g hg h) j

end StartSq

#print axioms StartSq.ex_sq
#print axioms StartSq.zn_sq
#print axioms StartSq.one_sq
#print axioms StartSq.beta400
