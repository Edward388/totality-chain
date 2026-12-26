/-
  ym/ActLim — T45, UV2 step (e): the truncation is removed.  For SU(2) on every periodic box of Z^4 and every coupling β ≥ 0:
    z_even       M^L ≤ Z_(2m+2)(1) at every even order, M = ∫ w^46 > 0
    z_all        the partition functions stay above one positive constant from some order on
    lat_conv     **the finite-volume expectations Z_N(F)/Z_N(1) converge in the order N, at every β ≥ 0** (|F| ≤ 1)
    act_lim      **b (P − ⟨W⟩) ≤ (98 + 4 v) L in the limit**, b ≤ 2^v, 196 + 8 v ≤ 3 b, with P plaquettes and L links
  In ym/ActLog the order of truncation grows with the volume; here it is gone, and the constants do not depend on the volume.
  Lean 4 core only, no axioms.
-/
import ym.ActLog
import ym.LatSeqCauchy
import ym.BoxConv

namespace ActLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing LinkIntegral SU2Char LinkW WilsonMatch WilPart

theorem ex_one_le (x : Q) (hx : ratO.le ratR.zero x) : ∀ N, ratO.le ratR.one (ExpGain.ex N x)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.one = ratR.add ratR.zero (ratR.mul ratR.one ratR.one)
    lib_ring)
  | N + 1 => by
    have a := ratO.add_le_add _ _ _ _ (ex_one_le x hx N) (ratO.mul_nonneg _ _ (ExpRat.cfQ_nn (N + 1)) (GapWilson.pw_nn' x hx (N + 1)))
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) a
    lib_ring

/-- ∫ w^46 to the number of links -/
def mu (H : Nat) : Q := pwR ratR (haarSU2 (w0p 2 (2 * (0 + 23)))) (nLinks H)

theorem mu_pos (H : Nat) : YMChain.Pos ratR ratO (mu H) := by
  have a : ratO.le ratR.one (ratR.mul (cN ratR (2 ^ (2 * 6 * nLinks H))) (mu H)) := ActBound.mL_low 23 6 (by decide) (nLinks H)
  have p := ActLog.cN_pos (2 ^ (2 * 6 * nLinks H)) (ActMean.two_pos _)
  refine ⟨B2Box.nn_cancel ratR ratO _ _ p (ratO.le_trans _ _ _ one_nn a), fun e => ?_⟩
  rw [e] at a
  refine HaarGenS.one_ne (ratO.le_antisymm _ _ (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)) one_nn)
  generalize cN ratR (2 ^ (2 * 6 * nLinks H)) = x
  lib_ring

theorem fact_cN_pos (n : Nat) : YMChain.Pos ratR ratO (qN (factN n)) := by
  obtain ⟨f, ef⟩ := WilPart.fact_pos n
  rw [ef, ← HaarPos.cN_q]
  exact ActLog.cN_pos _ (Nat.succ_le_succ (Nat.zero_le _))

/-- **a lower bound of the partition function at every even order** -/
theorem z_even (H : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (m : Nat) :
    ratO.le (mu H) (ZNG SU2 haarSU2 H β (mpC oneQ) (2 * m + 2)) := by
  have w := wil_su2 H β hβ 0 m
  have x0 : ratO.le ratR.zero (ratR.mul (ratR.mul β (cN ratR (plaqL H).length)) (ratR.add ratR.one (ratR.neg (loss 0)))) :=
    ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hβ (B2Box.cN_nn ratR ratO one_nn _)) (loss_le 0)
  rw [ExpGain.E_ex] at w
  have a := ratO.mul_le_mul_right _ _ _ (ex_one_le _ x0 (2 * m + 2)) (mu_pos H).1
  have b : ratO.le (ratR.mul (ExpGain.ex (2 * m + 2) (ratR.mul (ratR.mul β (cN ratR (plaqL H).length)) (ratR.add ratR.one (ratR.neg (loss 0))))) (mu H))
      (ZNG SU2 haarSU2 H β (mpC oneQ) (2 * m + 2)) := by
    apply VThetaLo.le_of_sub_nn ratR ratO
    apply B2Box.nn_cancel ratR ratO _ _ (fact_cN_pos (2 * m + 2))
    refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ w) (R2aAbs.leq ratR ratO _ _ ?_)
    show ratR.add _ (ratR.neg (ratR.mul _ (mu H))) = _
    generalize ZNG SU2 haarSU2 H β (mpC oneQ) (2 * m + 2) = z
    generalize ExpGain.ex (2 * m + 2) _ = y
    generalize qN (factN (2 * m + 2)) = f
    generalize mu H = u
    lib_ring
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ a b)
  generalize mu H = u
  lib_ring

theorem le_dbl (m : Nat) : m ≤ 2 * m + 1 := by
  rw [show 2 * m + 1 = m + (m + 1) by lib_nat]
  exact Nat.le_add_right _ _

/-- **the partition functions stay above a positive constant** -/
theorem z_all (H : Nat) (β : Q) (hβ : ratPos.nn β) :
    ∃ c, ratPos.nn c ∧ c ≠ ratR.zero ∧ ∃ N0, ∀ n, N0 ≤ n → ratO.le c (ZNG SU2 haarSU2 H β (mpC ratR.one) n) := by
  have hm := mu_pos H
  obtain ⟨δ, hδ, hδ0, _, eδ⟩ := RNonnegOf.pick_delta (cN ratR 7) (mu H) (BoxConv.nn0 (B2Box.cN_nn ratR ratO one_nn 7)) (BoxConv.nn0 hm.1) hm.2
  obtain ⟨N1, hN1⟩ := ZNGCauchy.zng_cauchy SU2 haarSU2 HaarOKSU2.haar_ok (Nat.succ_pos 1) H β hβ δ hδ hδ0
  have e8 : mu H = ratR.add (ratR.add (ratR.add δ δ) (ratR.add δ δ)) (ratR.add (ratR.add δ δ) (ratR.add δ δ)) := by
    rw [eδ]
    show ratR.mul δ (ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))))) ratR.one) = _
    lib_ring
  refine ⟨ratR.add (ratR.add δ δ) (ratR.add δ δ), ratPos.nn_add _ _ (ratPos.nn_add _ _ hδ hδ) (ratPos.nn_add _ _ hδ hδ), fun e => ?_, N1, fun n hn => ?_⟩
  · apply hm.2
    rw [e8, e]
    lib_ring
  · have t : LibCauchy.Close ratR ratPos (ratR.mul ratR.one (ratR.add (ratR.add δ δ) (ratR.add δ δ)))
        (ZNG SU2 haarSU2 H β (mpC ratR.one) n) (ZNG SU2 haarSU2 H β (mpC ratR.one) (2 * n + 2)) :=
      hN1 (mpC ratR.one) ratR.one one_nn (GapWilsonZ.bd_one SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) n (2 * n + 2) hn
        (Nat.le_trans hn (Nat.le_succ_of_le (le_dbl n)))
    have t2 : ratO.le (ratR.add (ZNG SU2 haarSU2 H β (mpC ratR.one) (2 * n + 2)) (ratR.neg (ZNG SU2 haarSU2 H β (mpC ratR.one) n)))
        (ratR.mul ratR.one (ratR.add (ratR.add δ δ) (ratR.add δ δ))) := t.2
    have z := z_even H β (BoxConv.le0 hβ) n
    have z' : ratO.le (mu H) (ZNG SU2 haarSU2 H β (mpC ratR.one) (2 * n + 2)) := z
    rw [e8] at z'
    apply VThetaLo.le_of_sub_nn ratR ratO
    refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ t2) (UVRec.to_sub ratR ratO _ _ z')) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize ZNG SU2 haarSU2 H β (mpC ratR.one) (2 * n + 2) = x
    generalize ZNG SU2 haarSU2 H β (mpC ratR.one) n = y
    lib_ring

/-- **the finite-volume SU(2) expectations exist at every coupling** -/
theorem lat_conv (H : Nat) (β : Q) (hβ : ratPos.nn β) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) ratR.one F) : RCauchy (latSeqG SU2 haarSU2 H β F) := by
  obtain ⟨c, hc, hc0, N0, h⟩ := z_all H β hβ
  exact LatSeqCauchy.lat_cauchy SU2 haarSU2 HaarOKSU2.haar_ok (Nat.succ_pos 1) H β hβ F hF c hc hc0 N0 h

/-- |W| ≤ P -/
theorem bd_W (H : Nat) : BoundE.Bd ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) (cN ratR (plaqL H).length) (wilsonSumG SU2 H) := by
  have y := ActMean.bd_Y SU2 haarSU2 HaarOKSU2.haar_ok H ratR.one (Nat.succ_pos 1) one_nn
  have y' := BoundE.bd_ext ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) _ (Yc SU2 H ratR.one) (wilsonSumG SU2 H) (fun c => by
    show evP (HaarGenI.valOf (2 * SU2.N * SU2.N) c) (mpMul (mpC ratR.one) (wilsonSumG SU2 H)) = evP (HaarGenI.valOf (2 * SU2.N * SU2.N) c) (wilsonSumG SU2 H)
    rw [LinkW.eM, evP_C]
    generalize evP (HaarGenI.valOf (2 * SU2.N * SU2.N) c) (wilsonSumG SU2 H) = x
    lib_ring) y
  rw [show ratR.mul ratR.one (cN ratR (plaqL H).length) = cN ratR (plaqL H).length by lib_ring] at y'
  exact y'

/-- the comparison of two orders: d = (B − C) z − b w moves by at most 2 B η -/
theorem move (B C b p η z z' w w' : Q) (hB : B = ratR.mul b p) (hb : ratO.le ratR.zero b) (hCB : ratO.le C B) (hC : ratO.le ratR.zero C)
    (hη : ratO.le ratR.zero η) (hz : ratO.le (ratR.add z (ratR.neg z')) η) (hw : ratO.le (ratR.add w' (ratR.neg w)) (ratR.mul p η))
    (hd : ratO.le (ratR.add (ratR.mul B z') (ratR.neg (ratR.mul b w'))) (ratR.mul C z')) :
    ratO.le (ratR.neg (ratR.mul (ratR.add B B) η)) (ratR.add (ratR.mul C z) (ratR.neg (ratR.add (ratR.mul B z) (ratR.neg (ratR.mul b w))))) := by
  have a1 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hCB) (UVRec.to_sub ratR ratO _ _ hz)
  have a2 := ratO.mul_nonneg _ _ hb (UVRec.to_sub ratR ratO _ _ hw)
  have a3 := UVRec.to_sub ratR ratO _ _ hd
  have a4 := ratO.mul_nonneg _ _ hC hη
  apply VThetaLo.le_of_sub_nn ratR ratO
  refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ a1 a2) (UVRec.nn_add ratR ratO _ _ a3 a4)) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [hB]
  lib_ring

/-- **the mean Wilson action of SU(2) without truncation: b (P − ⟨W⟩) ≤ (98 + 4 v) L in the limit** -/
theorem act_lim (H v b : Nat) (hL : 1 ≤ nLinks H) (hb : 1 ≤ b) (hv : b ≤ 2 ^ v) (hc : 196 + 8 * v ≤ 3 * b) :
    RNonneg (fun N => ratR.add (cN ratR ((98 + 4 * v) * nLinks H)) (ratR.neg (ratR.add (cN ratR (b * (plaqL H).length))
      (ratR.neg (ratR.mul (cN ratR b) (latSeqG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) N)))))) := by
  intro e he
  have b0 := B2Box.cN_nn ratR ratO one_nn b
  obtain ⟨c, c0, cne, N0, hlow⟩ := z_all H (cN ratR b) (BoxConv.nn0 b0)
  have e0 : ratO.le ratR.zero e := BoxConv.le0 he.1
  have ec : YMChain.Pos ratR ratO (ratR.mul e c) := ⟨ratO.mul_nonneg _ _ e0 (BoxConv.le0 c0), GapWilsonLim.mul_ne ratR ratO e c e0 he.2 cne⟩
  obtain ⟨δ, hδ, hδ0, hle, _⟩ := RNonnegOf.pick_delta (cN ratR (8 * (b * (plaqL H).length))) (ratR.mul e c)
    (BoxConv.nn0 (B2Box.cN_nn ratR ratO one_nn _)) (BoxConv.nn0 ec.1) ec.2
  obtain ⟨N1, hN1⟩ := ZNGCauchy.zng_cauchy SU2 haarSU2 HaarOKSU2.haar_ok (Nat.succ_pos 1) H (cN ratR b) (BoxConv.nn0 b0) δ hδ hδ0
  have d0 := BoxConv.le0 hδ
  have η0 := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ d0 d0) (UVRec.nn_add ratR ratO _ _ d0 d0)
  have CB : (98 + 4 * v) * nLinks H ≤ b * (plaqL H).length := by
    obtain ⟨eP, eL⟩ := ActLog.len_box H
    have s1 : 1 ≤ (sites H).length := by
      rw [eL] at hL
      cases q : (sites H).length with
      | zero =>
        rw [q] at hL
        exact absurd hL (Nat.not_succ_le_zero 0)
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    rw [eP, eL]
    exact (ActLog.cnt _ v b s1 hc).2
  refine ⟨N0 + N1, fun n hn => ?_⟩
  have n0 := Nat.le_trans (Nat.le_add_right N0 N1) hn
  have n1 := Nat.le_trans (Nat.le_add_left N1 N0) hn
  have key : ∃ m, N1 ≤ 2 * m + 1 ∧ 2 * (b * (plaqL H).length * (b * (plaqL H).length)) ≤ m + 1 ∧
      b * (plaqL H).length + b * (plaqL H).length + 2 * (v + 6) * nLinks H ≤ 2 * m + 2 := by
    refine ⟨N1 + 2 * (b * (plaqL H).length * (b * (plaqL H).length)) + (b * (plaqL H).length + b * (plaqL H).length + 2 * (v + 6) * nLinks H), ?_, ?_, ?_⟩
    · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (le_dbl _)
    · exact Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · exact Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (le_dbl _))
  obtain ⟨m, m1, m2, m3⟩ := key
  have A := ActLog.act_log H v b m hL hb hv hc m2 m3
  have tz : LibCauchy.Close ratR ratPos (ratR.mul ratR.one (ratR.add (ratR.add δ δ) (ratR.add δ δ)))
      (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n) (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) (2 * m + 1)) :=
    hN1 (mpC ratR.one) ratR.one one_nn (GapWilsonZ.bd_one SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) n (2 * m + 1) n1 m1
  have tw : LibCauchy.Close ratR ratPos (ratR.mul (cN ratR (plaqL H).length) (ratR.add (ratR.add δ δ) (ratR.add δ δ)))
      (ZNG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) n) (ZNG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) (2 * m + 1)) :=
    hN1 (wilsonSumG SU2 H) (cN ratR (plaqL H).length) (B2Box.cN_nn ratR ratO one_nn _) (bd_W H) n (2 * m + 1) n1 m1
  have tz1 : ratO.le (ratR.add (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n) (ratR.neg (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) (2 * m + 1))))
      (ratR.mul ratR.one (ratR.add (ratR.add δ δ) (ratR.add δ δ))) := tz.1
  rw [show ratR.mul ratR.one (ratR.add (ratR.add δ δ) (ratR.add δ δ)) = ratR.add (ratR.add δ δ) (ratR.add δ δ) by lib_ring] at tz1
  have tw2 : ratO.le (ratR.add (ZNG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) (2 * m + 1)) (ratR.neg (ZNG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) n)))
      (ratR.mul (cN ratR (plaqL H).length) (ratR.add (ratR.add δ δ) (ratR.add δ δ))) := tw.2
  rw [← SU2CharExp.cN_mul] at A
  have D := move (cN ratR (b * (plaqL H).length)) (cN ratR ((98 + 4 * v) * nLinks H)) (cN ratR b) (cN ratR (plaqL H).length) _ _ _ _ _
    (SU2CharExp.cN_mul ratR b (plaqL H).length) b0 (SU2CharExp.cN_mono ratR ratO one_nn _ _ CB) (B2Box.cN_nn ratR ratO one_nn _) η0 tz1 tw2 A
  have zl : ratO.le c (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n) := hlow n n0
  have zp : YMChain.Pos ratR ratO (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n) := ⟨ratO.le_trans _ _ _ (BoxConv.le0 c0) zl, fun q => by
    rw [q] at zl
    exact cne (ratO.le_antisymm _ _ zl (BoxConv.le0 c0))⟩
  have iv : ratR.mul (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n) (invQ (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n)) = ratR.one := mul_invQ _ zp.2
  have g1 := ratO.mul_nonneg _ _ e0 (UVRec.to_sub ratR ratO _ _ zl)
  have g2 := UVRec.to_sub ratR ratO _ _ hle
  have g3 := UVRec.to_sub ratR ratO _ _ D
  have e8 : ratR.mul (ratR.add (cN ratR (b * (plaqL H).length)) (cN ratR (b * (plaqL H).length))) (ratR.add (ratR.add δ δ) (ratR.add δ δ)) =
      ratR.mul (cN ratR (8 * (b * (plaqL H).length))) δ := by
    rw [SU2CharExp.cN_mul ratR 8 (b * (plaqL H).length)]
    show _ = ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))) _) δ
    generalize cN ratR (b * (plaqL H).length) = x
    lib_ring
  rw [e8] at g3
  show ratO.le (ratR.neg e) (ratR.add (cN ratR ((98 + 4 * v) * nLinks H)) (ratR.neg (ratR.add (cN ratR (b * (plaqL H).length))
      (ratR.neg (ratR.mul (cN ratR b) (ratR.mul (ZNG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) n) (invQ (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n))))))))
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ zp
  refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ g1 (UVRec.nn_add ratR ratO _ _ g2 g3)) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize invQ (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n) = j at iv ⊢
  generalize ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n = z at iv ⊢
  generalize ZNG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) n = w
  generalize ratR.mul (cN ratR (8 * (b * (plaqL H).length))) δ = y
  generalize cN ratR (b * (plaqL H).length) = B
  generalize cN ratR ((98 + 4 * v) * nLinks H) = C
  generalize cN ratR b = b'
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul C z) (ratR.neg (ratR.add (ratR.mul B z) (ratR.neg (ratR.mul (ratR.mul b' w) ratR.one))))) (ratR.mul e z)) (by lib_ring) ?_
  rw [← iv]
  lib_ring

end ActLim

#print axioms ActLim.z_even
#print axioms ActLim.z_all
#print axioms ActLim.lat_conv
#print axioms ActLim.bd_W
#print axioms ActLim.move
#print axioms ActLim.act_lim
