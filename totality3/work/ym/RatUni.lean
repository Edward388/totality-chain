/-
  ym/RatUni — T45, CL1-b3, step 4c: the ratio that defines the box coupling from below, with a coefficient of β that does not depend on
  the side.  P plaquettes, L links, l_j = 120/(4j+122), q_j = (2j + 59)².
    one_abs   Z_one(β) ≤ e_N(βP) + T
    rat_uni   **1 ≤ q_j^L (e_N(βP l_j) + 2T) (e_N(100β) ratS(β) + T')** on every box of side 2^k, k ≥ 1
  With j of the size of βP this says −log ratS(β) ≤ 100 β + (a multiple of L) · log(βP) up to errors that tend to 0 with N: the
  coefficient of β is uniform in k (it was 2·4^k in ym/RatLow), the logarithmic term is not.  Lean 4 core only, no axioms.
-/
import ym.TwoLow

namespace RatUni

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos UnitAct BgPlaq OneLow
open SphPos hiding nP
open RadMom (ab)
open LinkGauge (plqS)
open TwistBox RpPlaq RpTwist BoxFlux RpLim LinkW TwoUp RatUp RatLow TwoLow
open LinkIntegral (pwR)
open SU2Char (cN)

/-- |x| ≤ P gives |β x| ≤ 4βP -/
theorem ab4 (k : Nat) (β x : Q) (hβ : ratO.le ratR.zero β) (h : ab ratR ratO x (nP k)) : ab ratR ratO (ratR.mul β x) (bL k β) := by
  have P0 := nP_nn k
  have P3 := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ P0 P0) P0
  exact ab_mul β _ _ hβ
    ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ h.1) P3) (by lib_ring),
      UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ h.2) P3) (by lib_ring)⟩

/-- **the singly twisted partition function from above** -/
theorem one_abs (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (m : Nat) :
    ratO.le (zt SU2 haarSU2 (sg F1) k β (2 * m + 2)) (ratR.add (ee (2 * m + 2) (ratR.mul β (nP k))) (TT (bL k β) (2 * m + 2))) := by
  have a := int_mono (nL k) (Ep (YL SU2.N β (plqS (sg F1) k)) (2 * m + 2))
    (mpScale (ratR.add (ee (2 * m + 2) (ratR.mul β (nP k))) (TT (bL k β) (2 * m + 2))) [] (mpC oneQ)) (fun c hc hu => by
    rw [HaarGenE.evC_scale0 SU2, ev_w1, show evC SU2.N (mpC oneQ) c = ratR.one from evP_C _ _]
    have s := s1_ab k c hc hu
    have d := UVRec.to_sub ratR ratO _ _ s.1
    have xd : ab ratR ratO (ratR.mul β (ratR.add (nP k) (ratR.neg (S1 k c)))) (bL k β) := ab_mul β _ _ hβ
      ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ s.2) (UVRec.nn_add ratR ratO _ _ (nP_nn k) (nP_nn k))) (by lib_ring),
        UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ d (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (nP_nn k) (nP_nn k)) (UVRec.nn_add ratR ratO _ _ (nP_nn k) (nP_nn k)))) (by lib_ring)⟩
    have p := (sp (bL k β) _ _ (ab4 k β _ hβ s) xd (2 * m + 2)).1
    rw [show ratR.add (ratR.mul β (S1 k c)) (ratR.mul β (ratR.add (nP k) (ratR.neg (S1 k c)))) = ratR.mul β (nP k) from by lib_ring] at p
    have g := UVRec.to_sub ratR ratO _ _ (ee_one (2 * m + 2) _ (ratO.mul_nonneg _ _ hβ d))
    have n := ratO.mul_nonneg _ _ (ev_nn (ratR.mul β (S1 k c)) m) g
    exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ n (UVRec.to_sub ratR ratO _ _ p)) (by lib_ring))
  rw [HaarGenS.integN_scale, HaarGenE.integN_one SU2 haarSU2 HaarOKSU2.haar_ok] at a
  exact ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul _ ratR.one = _
    lib_ring))

theorem l5_nn (j : Nat) : ratO.le ratR.zero (l5 j) := by
  have p : YMChain.Pos ratR ratO (qN (4 * j + 122)) := by
    rw [← HaarPos.cN_q]
    exact ActLog.cN_pos _ (Nat.succ_le_succ (Nat.zero_le _))
  apply B2Box.nn_cancel ratR ratO _ _ p
  rw [l5_mul, ← HaarPos.cN_q]
  exact B2Box.cN_nn ratR ratO one_nn 120

/-- the constant q_j^L -/
def cK (k j : Nat) : Q := pwR ratR (qN ((2 * (j + 29) + 1) * (2 * (j + 29) + 1))) (nL k)

theorem cK_nn (k j : Nat) : ratO.le ratR.zero (cK k j) := ExpProdTail.pw_nn ratR ratO _ (by
  rw [← HaarPos.cN_q]
  exact B2Box.cN_nn ratR ratO one_nn _) one_nn (nL k)

/-- βP l_j -/
def eX (k : Nat) (β : Q) (j : Nat) : Q := ratR.mul β (ratR.mul (nP k) (l5 j))

theorem ab_frac (P x : Q) (hP : ratO.le ratR.zero P) (h0 : ratO.le ratR.zero x) (h1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg x))) :
    ab ratR ratO (ratR.mul P x) P :=
  ⟨UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hP h1) (by lib_ring),
    UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ hP (ratO.mul_nonneg _ _ hP h0)) (by lib_ring)⟩

/-- **the ratio from below, with a coefficient of β uniform in the side** -/
theorem rat_uni (i : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) :
    ratO.le ratR.one (ratR.mul (ratR.mul (cK (i + 1) j) (ratR.add (ee (2 * m + 2) (eX (i + 1) β j)) (ratR.add (TT (bL (i + 1) β) (2 * m + 2)) (TT (bL (i + 1) β) (2 * m + 2)))))
      (ratR.add (ratR.mul (ee (2 * m + 2) (ratR.mul β (cN ratR 100))) (TwistRat.ratS (i + 1) β (2 * m + 2))) (TT (bW (i + 1) β) (2 * m + 2)))) := by
  have h1 := UVRec.to_sub ratR ratO _ _ (one_abs (i + 1) β hβ m)
  have h2 := UVRec.to_sub ratR ratO _ _ (two_low i β hβ j m)
  have e : ratR.mul (TwistRat.ratS (i + 1) β (2 * m + 2)) (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) = zt SU2 haarSU2 (sg FF) (i + 1) β (2 * m + 2) :=
    TwistRat.ratS_mul (i + 1) β m
  have z : ratO.le ratR.one (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) := TwistRat.zt_low i β (sg F1) m
  have zp : YMChain.Pos ratR ratO (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) := ⟨ratO.le_trans _ _ _ one_nn z, fun h => HaarGenS.one_ne (ratO.le_antisymm _ _ (by rw [h] at z; exact z) one_nn)⟩
  have z' := UVRec.to_sub ratR ratO _ _ z
  have h3 : ratO.le ratR.one (ratR.mul (cK (i + 1) j) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 29)))) (nL (i + 1)))) := by
    unfold cK
    rw [← HeatDec.pw_mul_pw]
    exact pw_ge _ (LinkWSU2.w_low (2 * (j + 29))) (nL (i + 1))
  have h3' := UVRec.to_sub ratR ratO _ _ h3
  have aq : aT (i + 1) β j = ratR.mul β (ratR.mul (nP (i + 1)) (ratR.add ratR.one (ratR.neg (l5 j)))) := ratR.mul_assoc _ _ _
  have xa : ab ratR ratO (aT (i + 1) β j) (bL (i + 1) β) := by
    rw [aq]
    exact ab4 (i + 1) β _ hβ (ab_frac _ _ (nP_nn (i + 1)) (l5_le j) (ratO.le_trans _ _ _ (l5_nn j) (R2aAbs.leq ratR ratO _ _ (by lib_ring))))
  have xe : ab ratR ratO (eX (i + 1) β j) (bL (i + 1) β) := ab4 (i + 1) β _ hβ (ab_frac _ _ (nP_nn (i + 1)) (l5_nn j) (l5_le j))
  have h4 := (sp (bL (i + 1) β) _ _ xa xe (2 * m + 2)).2
  rw [show ratR.add (aT (i + 1) β j) (eX (i + 1) β j) = ratR.mul β (nP (i + 1)) from by
    rw [aq]
    unfold eX
    lib_ring] at h4
  have h4' := UVRec.to_sub ratR ratO _ _ h4
  have h5 := UVRec.to_sub ratR ratO _ _ (ee_one (2 * m + 2) (aT (i + 1) β j) (aT_nn (i + 1) β hβ j))
  have t1 := tt_nn (bL (i + 1) β) (bL_nn (i + 1) β hβ) (2 * m + 2)
  have t2 := tt_nn (bW (i + 1) β) (bW_nn (i + 1) β hβ) (2 * m + 2)
  have d0 := ev_nn (eX (i + 1) β j) m
  have c0 := cK_nn (i + 1) j
  rw [← e] at h2
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ zp
  generalize zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2) = w at *
  generalize TwistRat.ratS (i + 1) β (2 * m + 2) = r at *
  generalize ee (2 * m + 2) (aT (i + 1) β j) = A at *
  generalize ee (2 * m + 2) (eX (i + 1) β j) = D at *
  generalize ee (2 * m + 2) (ratR.mul β (nP (i + 1))) = E at *
  generalize ee (2 * m + 2) (ratR.mul β (cN ratR 100)) = H at *
  generalize TT (bL (i + 1) β) (2 * m + 2) = T at *
  generalize TT (bW (i + 1) β) (2 * m + 2) = U at *
  generalize cK (i + 1) j = c at *
  generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 29)))) (nL (i + 1)) = M at *
  have y0 := UVRec.nn_add ratR ratO _ _ d0 (UVRec.nn_add ratR ratO _ _ t1 t1)
  have cy := ratO.mul_nonneg _ _ c0 y0
  have w0 : ratO.le ratR.zero w := zp.1
  have A0 : ratO.le ratR.zero A := ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ h5 one_nn) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  -- w ≤ E + T ≤ A D + 2 T ≤ A (D + 2 T) ≤ (c M) A (D + 2 T) ≤ c (D + 2 T) (H r w + U)
  have s1 := UVRec.nn_add ratR ratO _ _ h1 (UVRec.nn_add ratR ratO _ _ h4' (ratO.mul_nonneg _ _ h5 (UVRec.nn_add ratR ratO _ _ t1 t1)))
  have s2 := UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h3' (ratO.mul_nonneg _ _ A0 y0)) (ratO.mul_nonneg _ _ cy h2)
  have s3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cy t2) z'
  refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ s1 (UVRec.nn_add ratR ratO _ _ s2 s3)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

end RatUni

#print axioms RatUni.one_abs
#print axioms RatUni.rat_uni
