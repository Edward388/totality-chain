/-
  ym/RatUp — T45, CL1-b2x, step 4: the ratio of the doubly and the singly twisted partition function, which defines the box
  coupling t_k, decays exponentially in β at a fixed box.  P plaquettes, L links, l_j = 96/(4j+98).
    zt_zero     Z(0) = 1
    two_abs     Z_two(β) ≤ e_N(β (P − 2/3)) + 2 T
    rat_up      Z_two(β) ≤ (e_N(d) + errors) q_j^L Z_one(β), d = −2β/3 + βP l_j, q_j = (2j + 47)²
    ratS_up     **ratS(β) ≤ (e_N(−2β/3 + βP l_j) + errors) q_j^L**, for every j, β ≥ 0 and even order N
  The errors are the TT of ym/RpLim and tend to 0 with N.  With j of the size of βP the bound is e^{−2β/3} times a polynomial in β.
  The box is fixed: nothing is said here about the decrease of t_k in k.  Lean 4 core only, no axioms.
-/
import ym.OneLow
import ym.TwistRat
import ym.HeatDec

namespace RatUp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos UnitAct BgPlaq OneLow
open SphPos hiding nP
open RadMom (ab)
open LinkGauge (plqS)
open PlaqW TwistBox RpPlaq RpTwist BoxFlux RpLim LinkW WilPart TwoUp
open LinkIntegral (pwR)

theorem ee_zero : ∀ N, ee N ratR.zero = ratR.one
  | 0 => by
    show ratR.add ratR.zero (ratR.mul ratR.one ratR.one) = ratR.one
    lib_ring
  | n + 1 => by
    show ratR.add (ee n ratR.zero) (ratR.mul (ExpRat.cfQ (n + 1)) (ratR.mul (pwR ratR ratR.zero n) ratR.zero)) = ratR.one
    rw [ee_zero n]
    lib_ring

/-- **the partition function at β = 0** -/
theorem zt_zero (s : St → Nat × Nat → Q) (k N : Nat) : zt SU2 haarSU2 s k ratR.zero N = ratR.one := by
  have v : ∀ c, evC SU2.N (Ep (YL SU2.N ratR.zero (plqS s k)) N) c = evC SU2.N (mpC oneQ) c := fun c => by
    refine Eq.trans ?_ (evP_C _ _).symm
    show evP (valOf 8 c) (Ep (YL SU2.N ratR.zero (plqS s k)) N) = _
    rw [ev_Ep, ev_YS, show ∀ x, ratR.mul ratR.zero x = ratR.zero from fun x => by lib_ring]
    exact ee_zero N
  refine Eq.trans ?_ (HaarGenE.integN_one SU2 haarSU2 HaarOKSU2.haar_ok (nL k))
  exact ratO.le_antisymm _ _ (int_mono (nL k) _ _ (fun c _ _ => R2aAbs.leq ratR ratO _ _ (v c))) (int_mono (nL k) _ _ (fun c _ _ => R2aAbs.leq ratR ratO _ _ (v c).symm))

theorem two_abs (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (m : Nat) :
    ratO.le (zt SU2 haarSU2 (sg FF) k β (2 * m + 2))
      (ratR.add (ratR.add (ee (2 * m + 2) (ratR.mul β (mS k))) (TT (bT k β ratR.zero) (2 * m + 2))) (TT (bT k β ratR.zero) (2 * m + 2))) := by
  have a := two_up k β ratR.zero hβ (ratO.le_refl _) m
  rw [zt_zero, show ratR.add β ratR.zero = β from by lib_ring] at a
  refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  generalize TT (bT k β ratR.zero) (2 * m + 2) = T
  generalize ee (2 * m + 2) (ratR.mul β (mS k)) = E
  lib_ring

/-- the error is not negative -/
theorem tt_nn (b : Q) (hb : ratO.le ratR.zero b) (N : Nat) : ratO.le ratR.zero (TT b N) := by
  have z : ab ratR ratO ratR.zero b := ⟨hb, UVRec.of_cert ratR ratO _ _ b hb (by lib_ring)⟩
  have s := (sp b ratR.zero ratR.zero z z N).1
  rw [show ratR.add ratR.zero ratR.zero = ratR.zero from by lib_ring, ee_zero] at s
  exact ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ s) (R2aAbs.leq ratR ratO _ _ (by lib_ring))

/-- 1/3 -/
def i3 : Q := invQ (SU2Char.cN ratR 3)

theorem i3_nn : ratO.le ratR.zero i3 := (inv_pos _ (ActLog.cN_pos 3 (Nat.succ_pos 2))).1

theorem i3_one : ratR.add (ratR.add i3 i3) i3 = ratR.one := by
  have i : ratR.mul (SU2Char.cN ratR 3) i3 = ratR.one := mul_invQ _ (ActLog.cN_pos 3 (Nat.succ_pos 2)).2
  have i' : ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) i3 = ratR.one := i
  rw [← i']
  lib_ring

theorem i3_le : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg i3)) := by
  refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ i3_nn i3_nn) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (ratR.add (ratR.add i3 i3) i3) (ratR.neg i3)) (by lib_ring) ?_
  rw [i3_one]

/-- the exponent −2β/3 + βP l_j -/
def dX (k : Nat) (β : Q) (j : Nat) : Q := ratR.add (ratR.neg (ratR.mul (ratR.add i3 i3) β)) (ratR.mul (ratR.mul β (nP k)) (loss j))

theorem dX_eq (k : Nat) (β : Q) (j : Nat) : ratR.add (aL k β j) (dX k β j) = ratR.mul β (mS k) := by
  unfold aL dX mS
  show _ = ratR.mul β (ratR.add (nP k) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) i3)))
  generalize nP k = p
  generalize loss j = l
  generalize i3 = i
  lib_ring

/-- the size used for the second error -/
def bX (k : Nat) (β : Q) : Q := ratR.mul β (ratR.add (ratR.add (nP k) (nP k)) (ratR.add ratR.one ratR.one))

theorem loss_nn (j : Nat) : ratO.le ratR.zero (loss j) := by
  have p : YMChain.Pos ratR ratO (qN (4 * j + 98)) := by
    rw [← HaarPos.cN_q]
    exact ActLog.cN_pos _ (Nat.succ_le_succ (Nat.zero_le _))
  apply B2Box.nn_cancel ratR ratO _ _ p
  rw [loss_mul, ← HaarPos.cN_q]
  exact B2Box.cN_nn ratR ratO one_nn 96

theorem ab_a (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j : Nat) : ab ratR ratO (aL k β j) (bX k β) := by
  have x := ratO.mul_nonneg _ _ hβ (nP_nn k)
  have y := ratO.mul_nonneg _ _ x (loss_nn j)
  have z := aL_nn k β hβ j
  have t := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ x hβ) hβ
  constructor
  · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ t y) ?_
    unfold aL bX
    generalize nP k = p
    generalize loss j = l
    lib_ring
  · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ t x) z) ?_
    unfold bX
    generalize nP k = p
    generalize aL k β j = a
    lib_ring

theorem ab_d (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j : Nat) : ab ratR ratO (dX k β j) (bX k β) := by
  have x := ratO.mul_nonneg _ _ hβ (nP_nn k)
  have y := ratO.mul_nonneg _ _ x (loss_nn j)
  have y' := ratO.mul_nonneg _ _ x (loss_le j)
  have u := ratO.mul_nonneg _ _ hβ i3_nn
  have v := ratO.mul_nonneg _ _ hβ i3_le
  constructor
  · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ x y') (UVRec.nn_add ratR ratO _ _ hβ hβ)) (UVRec.nn_add ratR ratO _ _ u u)) ?_
    unfold dX bX
    generalize nP k = p
    generalize loss j = l
    generalize i3 = i
    lib_ring
  · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ x x) y) (UVRec.nn_add ratR ratO _ _ v v)) ?_
    unfold dX bX
    generalize nP k = p
    generalize loss j = l
    generalize i3 = i
    lib_ring

/-- the constant q_j^L -/
def cJ (k j : Nat) : Q := pwR ratR (qN ((2 * (j + 23) + 1) * (2 * (j + 23) + 1))) (nL k)

theorem pw_ge (x : Q) (hx : ratO.le ratR.one x) : ∀ n, ratO.le ratR.one (pwR ratR x n)
  | 0 => ratO.le_refl _
  | n + 1 => by
    have a := UVRec.to_sub ratR ratO _ _ (pw_ge x hx n)
    have b := UVRec.to_sub ratR ratO _ _ hx
    show ratO.le ratR.one (ratR.mul (pwR ratR x n) x)
    generalize pwR ratR x n = y at a ⊢
    exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ a b) (ratO.mul_nonneg _ _ a b)) (by lib_ring)

theorem cJ_nn (k j : Nat) : ratO.le ratR.zero (cJ k j) := ExpProdTail.pw_nn ratR ratO _ (by
  rw [← HaarPos.cN_q]
  exact B2Box.cN_nn ratR ratO one_nn _) one_nn (nL k)

/-- the two errors -/
def er (k : Nat) (β : Q) (N : Nat) : Q := ratR.add (ratR.add (TT (bT k β ratR.zero) N) (TT (bT k β ratR.zero) N)) (TT (bX k β) N)

/-- **the doubly twisted partition function against the singly twisted one** -/
theorem rat_up (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) :
    ratO.le (zt SU2 haarSU2 (sg FF) k β (2 * m + 2))
      (ratR.mul (ratR.mul (ratR.add (ee (2 * m + 2) (dX k β j)) (er k β (2 * m + 2))) (cJ k j)) (zt SU2 haarSU2 (sg F1) k β (2 * m + 2))) := by
  have h1 := two_abs k β hβ m
  have h2 : ratO.le (ratR.mul (ee (2 * m + 2) (aL k β j)) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nL k))) (zt SU2 haarSU2 (sg F1) k β (2 * m + 2)) := by
    have o := one_low k β hβ j m
    rw [ExpGain.E_ex (aL k β j) (2 * m + 2)] at o
    change ratO.le (ratR.mul (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (aL k β j))) _) _ at o
    apply UVRec.of_sub ratR ratO
    refine B2Box.nn_cancel ratR ratO _ _ (ActLim.fact_cN_pos (2 * m + 2)) (ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ o) (R2aAbs.leq ratR ratO _ _ ?_))
    generalize qN (factN (2 * m + 2)) = f
    generalize ee (2 * m + 2) (aL k β j) = a
    generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nL k) = b
    lib_ring
  have h3 : ratO.le ratR.one (ratR.mul (cJ k j) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nL k))) := by
    unfold cJ
    rw [← HeatDec.pw_mul_pw]
    exact pw_ge _ (LinkWSU2.w_low (2 * (j + 23))) (nL k)
  have h4 := (sp (bX k β) (aL k β j) (dX k β j) (ab_a k β hβ j) (ab_d k β hβ j) (2 * m + 2)).2
  rw [dX_eq] at h4
  have h5 := UVRec.to_sub ratR ratO _ _ (ee_one (2 * m + 2) (aL k β j) (aL_nn k β hβ j))
  have t1 := tt_nn (bT k β ratR.zero) (ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ hβ (ratO.le_refl _)) (UVRec.nn_add ratR ratO _ _ (nP_nn k) (nP_nn k))) (2 * m + 2)
  have t2 := tt_nn (bX k β) (ratO.mul_nonneg _ _ hβ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (nP_nn k) (nP_nn k)) (UVRec.nn_add ratR ratO _ _ one_nn one_nn))) (2 * m + 2)
  have d0 := ev_nn (dX k β j) m
  have c0 := cJ_nn k j
  have a0 := ev_nn (aL k β j) m
  unfold er
  generalize zt SU2 haarSU2 (sg FF) k β (2 * m + 2) = z2 at *
  generalize zt SU2 haarSU2 (sg F1) k β (2 * m + 2) = z1 at *
  generalize ee (2 * m + 2) (aL k β j) = A at *
  generalize ee (2 * m + 2) (dX k β j) = D at *
  generalize ee (2 * m + 2) (ratR.mul β (mS k)) = E at *
  generalize TT (bT k β ratR.zero) (2 * m + 2) = T at *
  generalize TT (bX k β) (2 * m + 2) = T' at *
  generalize cJ k j = c at *
  generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nL k) = M at *
  have e0 := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ t1 t1) t2
  have y0 := UVRec.nn_add ratR ratO _ _ d0 e0
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ y0 c0) (UVRec.to_sub ratR ratO _ _ h2)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a0 y0) (UVRec.to_sub ratR ratO _ _ h3)))
    (ratO.mul_nonneg _ _ e0 h5)) (UVRec.to_sub ratR ratO _ _ h4)) (UVRec.to_sub ratR ratO _ _ h1)) (by lib_ring)

/-- **the ratio that defines the box coupling decays exponentially in β at a fixed box** -/
theorem ratS_up (i : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) :
    ratO.le (TwistRat.ratS (i + 1) β (2 * m + 2)) (ratR.mul (ratR.add (ee (2 * m + 2) (dX (i + 1) β j)) (er (i + 1) β (2 * m + 2))) (cJ (i + 1) j)) := by
  have a := rat_up (i + 1) β hβ j m
  have e : ratR.mul (TwistRat.ratS (i + 1) β (2 * m + 2)) (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) = zt SU2 haarSU2 (sg FF) (i + 1) β (2 * m + 2) :=
    TwistRat.ratS_mul (i + 1) β m
  have z : ratO.le ratR.one (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) := TwistRat.zt_low i β (sg F1) m
  have zp : YMChain.Pos ratR ratO (zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2)) := ⟨ratO.le_trans _ _ _ one_nn z, fun h => HaarGenS.one_ne (ratO.le_antisymm _ _ (by rw [h] at z; exact z) one_nn)⟩
  rw [← e] at a
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ zp (ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a) (R2aAbs.leq ratR ratO _ _ ?_))
  generalize zt SU2 haarSU2 (sg F1) (i + 1) β (2 * m + 2) = w
  generalize TwistRat.ratS (i + 1) β (2 * m + 2) = r
  generalize ratR.mul (ratR.add (ee (2 * m + 2) (dX (i + 1) β j)) (er (i + 1) β (2 * m + 2))) (cJ (i + 1) j) = x
  lib_ring

end RatUp

#print axioms RatUp.zt_zero
#print axioms RatUp.two_abs
#print axioms RatUp.rat_up
#print axioms RatUp.ratS_up
