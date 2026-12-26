/-
  ym/ActMean — T45, UV2 step (d): the mean of the Wilson action of SU(2) in the truncated Wilson weight, at every coupling, box and
  truncation order in the stated range.
    z_eqF       I(F · n! E_n(β W)) = n! Z_n(F), for every gauge group and every F
    bd_Y        |β W| ≤ β P, certified, P the number of plaquettes
    act_mean    **2 s Z_{2m+1}(1) ≤ β Z_{2m+1}(W)** when β P / 2 + s + (d+1) = β P (1 − 96/(4k+6)), 1 ≤ 2^d M^(links), M = ∫ w^(2k)
  Subtracting from β P: the mean of β Σ_p (1 − w_p) is at most β P − 2 s = 2 (96/(4k+6) β P + d + 1), and d is of order (links) log k.
  Lean 4 core only, no axioms.
-/
import ym.WilPart
import ym.PeakMean
import ym.ExpGain

namespace ActMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact LinkIntegral SU2Char LinkW PlaqAlg PlaqCert PlaqW LinkTri WilsonMatch WilPart

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h) (H0 : Nat) (β : Q)

def ztF (F : MP) (j : Nat) : Q := mulQ (qdiv (qpow β j) (qN (factN j))) (integG G h H0 (mpMul F (mpPow (wilsonSumG G H0) j)))

theorem ztF_eq (F : MP) (j : Nat) : ratR.mul (qN (factN j)) (ztF G h H0 β F j) =
    (HaarGenE.haarGen G h hh (nLinks H0)).I ((HaarGenE.haarGen G h hh (nLinks H0)).mul F
      (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) j)) := by
  rw [(HaarGenE.haarGen G h hh (nLinks H0)).I_ext _ (mpMul (mpC (qpow β j)) (mpMul F (mpPow (wilsonSumG G H0) j))) (fun c => by
    refine ((HaarGenE.haarGen G h hh (nLinks H0)).ev_mul F (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) j) c).trans ?_
    rw [JensenHaar.ev_pw ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) c j]
    show ratR.mul (evP (HaarGenI.valOf (2 * G.N * G.N) c) F) (pwR ratR (evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpMul (mpC β) (wilsonSumG G H0))) j)
      = evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpMul (mpC (qpow β j)) (mpMul F (mpPow (wilsonSumG G H0) j)))
    rw [eM, eM, eM, evP_C, evP_C, ev_mpPow, pwR_mul, ExpRat.qpow_pw]
    generalize evP (HaarGenI.valOf (2 * G.N * G.N) c) F = f
    lib_ring)]
  have s := (HaarGenE.haarGen G h hh (nLinks H0)).I_smul (qpow β j) (mpMul F (mpPow (wilsonSumG G H0) j))
  refine Eq.trans ?_ s.symm
  unfold ztF
  rw [HaarGenP.integG_eq]
  show ratR.mul (qN (factN j)) (ratR.mul (ratR.mul (qpow β j) (invQ (qN (factN j)))) (HaarGenP.integN G h (nLinks H0) _)) = ratR.mul _ (HaarGenP.integN G h (nLinks H0) _)
  have i : ratR.mul (qN (factN j)) (invQ (qN (factN j))) = ratR.one := mul_invQ _ (WilPart.fact_ne j)
  generalize HaarGenP.integN G h (nLinks H0) (mpMul F (mpPow (wilsonSumG G H0) j)) = x
  generalize invQ (qN (factN j)) = v at i ⊢
  generalize qN (factN j) = f at i ⊢
  generalize qpow β j = b
  refine Eq.trans (b := ratR.mul (ratR.mul f v) (ratR.mul b x)) (by lib_ring) ?_
  rw [i]
  lib_ring

/-- **the truncated Wilson sums as integrals against the truncated exponential** -/
theorem z_eqF (F : MP) : ∀ n, (HaarGenE.haarGen G h hh (nLinks H0)).I ((HaarGenE.haarGen G h hh (nLinks H0)).mul F
    (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) n)) = ratR.mul (qN (factN n)) (ZNG G h H0 β F n)
  | 0 => by
    have t := ztF_eq G h hh H0 β F 0
    show (HaarGenE.haarGen G h hh (nLinks H0)).I ((HaarGenE.haarGen G h hh (nLinks H0)).mul F
      (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) 0)) = ratR.mul (qN (factN 0)) (ratR.add ratR.zero (ztF G h H0 β F 0))
    rw [← t]
    lib_ring
  | n + 1 => by
    have t := ztF_eq G h hh H0 β F (n + 1)
    rw [(HaarGenE.haarGen G h hh (nLinks H0)).I_ext _ ((HaarGenE.haarGen G h hh (nLinks H0)).add
        ((HaarGenE.haarGen G h hh (nLinks H0)).mul F (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) (n + 1)))
        ((HaarGenE.haarGen G h hh (nLinks H0)).mul ((HaarGenE.haarGen G h hh (nLinks H0)).const (cN ratR (n + 1)))
          ((HaarGenE.haarGen G h hh (nLinks H0)).mul F (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) n)))) (fun c => by
      have a1 := (HaarGenE.haarGen G h hh (nLinks H0)).ev_mul F (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) (n + 1)) c
      have a2 := (HaarGenE.haarGen G h hh (nLinks H0)).ev_add ((HaarGenE.haarGen G h hh (nLinks H0)).mul F (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) (n + 1))) ((HaarGenE.haarGen G h hh (nLinks H0)).mul ((HaarGenE.haarGen G h hh (nLinks H0)).const (cN ratR (n + 1))) ((HaarGenE.haarGen G h hh (nLinks H0)).mul F (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) n))) c
      have a3 := (HaarGenE.haarGen G h hh (nLinks H0)).ev_mul F (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) (n + 1)) c
      have a4 := (HaarGenE.haarGen G h hh (nLinks H0)).ev_mul ((HaarGenE.haarGen G h hh (nLinks H0)).const (cN ratR (n + 1))) ((HaarGenE.haarGen G h hh (nLinks H0)).mul F (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) n)) c
      have a5 := (HaarGenE.haarGen G h hh (nLinks H0)).ev_mul F (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) n) c
      have a6 := (HaarGenE.haarGen G h hh (nLinks H0)).ev_const (cN ratR (n + 1)) c
      have a7 := JensenHaar.ev_EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) c (n + 1)
      have a8 := JensenHaar.ev_EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) c n
      have a9 := JensenHaar.ev_pw ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) c (n + 1)
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9]
      show ratR.mul _ (ratR.add _ (ratR.mul _ _)) = _
      generalize (HaarGenE.haarGen G h hh (nLinks H0)).ev F c = f
      generalize PolyJensen.E ratR ((HaarGenE.haarGen G h hh (nLinks H0)).ev (Yc G H0 β) c) n = e
      generalize pwR ratR ((HaarGenE.haarGen G h hh (nLinks H0)).ev (Yc G H0 β) c) (n + 1) = p
      generalize cN ratR (n + 1) = z
      lib_ring), (HaarGenE.haarGen G h hh (nLinks H0)).I_add, (HaarGenE.haarGen G h hh (nLinks H0)).I_smul, z_eqF F n, ← t]
    show _ = ratR.mul (qN ((n + 1) * factN n)) (ratR.add (ZNG G h H0 β F n) (ztF G h H0 β F (n + 1)))
    rw [show factN (n + 1) = (n + 1) * factN n from rfl, qN_mul, HaarPos.cN_q]
    generalize ztF G h H0 β F (n + 1) = a
    generalize ZNG G h H0 β F n = b
    generalize qN (n + 1) = p
    generalize qN (factN n) = q
    lib_ring

/-- β Σ_p w_p over a list -/
def Wc (N : Nat) : List (Nat × Nat × Nat × Nat) → MP
  | [] => mpC ratR.zero
  | q :: r => mpAdd (mpMul (mpC β) (wM N q.1 q.2.1 q.2.2.1 q.2.2.2)) (Wc N r)

theorem ev_Wc (ρ : Nat → Q) (N : Nat) : ∀ qs, evP ρ (Wc β N qs) = ratR.mul β (sw ρ N qs)
  | [] => by
    show evP ρ (mpC ratR.zero) = ratR.mul β ratR.zero
    rw [evP_C]
    lib_ring
  | q :: r => by
    show evP ρ (mpAdd (mpMul (mpC β) (wM N q.1 q.2.1 q.2.2.1 q.2.2.2)) (Wc β N r)) =
      ratR.mul β (ratR.add (evP ρ (wM N q.1 q.2.1 q.2.2.1 q.2.2.2)) (sw ρ N r))
    rw [eA, eM, evP_C, ev_Wc ρ N r]
    lib_ring

theorem bd_Wc (n : Nat) (hN : 0 < G.N) (hβ : ratO.le ratR.zero β) : ∀ qs : List (Nat × Nat × Nat × Nat),
    (∀ q, q ∈ qs → q.1 < n ∧ q.2.1 < n ∧ q.2.2.1 < n ∧ q.2.2.2 < n) →
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) (ratR.mul (cN ratR qs.length) β) (Wc β G.N qs)
  | [], _ => BoundE.bd_mono ratR ratO (HaarGenE.haarGen G h hh n) ratR.zero _ _ (R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul ratR.zero β
      lib_ring)) (PeakMean.bd_const ratR ratO (HaarGenE.haarGen G h hh n) ratR.zero (ratO.le_refl _))
  | q :: r, hq => by
    have a := hq q (List.Mem.head r)
    have c : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) ratR.one (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2) :=
      cert_w G h hh n q.1 q.2.1 q.2.2.1 q.2.2.2 hN a.1 a.2.1 a.2.2.1 a.2.2.2
    have b := BoundE.bd_add ratR ratO (HaarGenE.haarGen G h hh n) _ _ _ _ (BoundE.bd_scale ratR ratO (HaarGenE.haarGen G h hh n) β _ _ hβ c)
      (bd_Wc n hN hβ r (fun q' h' => hq q' (List.Mem.tail _ h')))
    exact BoundE.bd_mono ratR ratO (HaarGenE.haarGen G h hh n) _ _ _ (R2aAbs.leq ratR ratO _ _ (by
      show _ = ratR.mul (ratR.add ratR.one (cN ratR r.length)) β
      lib_ring)) b

/-- **|β W| ≤ β P** -/
theorem bd_Y (hN : 0 < G.N) (hβ : ratO.le ratR.zero β) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ratR.mul β (cN ratR (plaqL H0).length)) (Yc G H0 β) := by
  have b := bd_Wc G h hh β (nLinks H0) hN hβ (plaqL H0) (fun q hq => GapWilson.quad_lt H0 q (memL_of q _ hq))
  have b' := BoundE.bd_ext ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) _ _ (Yc G H0 β) (fun c => by
    show evP (HaarGenI.valOf (2 * G.N * G.N) c) (Wc β G.N (plaqL H0)) = evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpMul (mpC β) (wilsonSumG G H0))
    have e : evP (HaarGenI.valOf (2 * G.N * G.N) c) (wilsonSumG G H0) = sw (HaarGenI.valOf (2 * G.N * G.N) c) G.N (plaqL H0) :=
      (wsum_ev G hN H0 _).symm.trans (sumR_nth (fun q => evP (HaarGenI.valOf (2 * G.N * G.N) c) (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2)) (plaqL H0))
    rw [eM, evP_C, e, ev_Wc]) b
  rw [ratR.mul_comm]
  exact b'

end

theorem two_pos : ∀ d : Nat, 1 ≤ 2 ^ d
  | 0 => Nat.le_refl _
  | d + 1 => by
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by
      show 2 ^ d * 2 = _
      lib_nat]
    exact Nat.le_trans (two_pos d) (Nat.le_add_right _ _)

/-- **the mean of the Wilson action of SU(2)**: the truncated partition function dominates E(β P / 2 + s), so the mean of β W is at least 2 s -/
theorem act_mean (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j m n d : Nat) (hn : n + (d + 1) = 2 * m + 2) (t s : Q)
    (ht : ratR.add t t = ratR.one) (ht0 : ratO.le ratR.zero t) (hs : ratO.le ratR.zero s)
    (he : ratR.add (ratR.add (ratR.mul t (ratR.mul β (cN ratR (plaqL H0).length))) s) (cN ratR (d + 1)) =
      ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (ratR.add ratR.one (ratR.neg (loss j))))
    (hr : ratO.le (ratR.add (ratR.add (ratR.mul t (ratR.mul β (cN ratR (plaqL H0).length))) s) (ratR.add (ratR.mul t (ratR.mul β (cN ratR (plaqL H0).length))) s))
      (cN ratR (n + 1)))
    (hM : ratO.le ratR.one (ratR.mul (cN ratR (2 ^ d)) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nLinks H0)))) :
    ratO.le (ratR.mul (ratR.add s s) (ZNG SU2 haarSU2 H0 β (mpC oneQ) (2 * m + 1))) (ratR.mul β (ZNG SU2 haarSU2 H0 β (wilsonSumG SU2 H0) (2 * m + 1))) := by
  have hN : 0 < SU2.N := Nat.succ_pos 1
  have b0 : ratO.le ratR.zero (ratR.mul β (cN ratR (plaqL H0).length)) := ratO.mul_nonneg _ _ hβ (B2Box.cN_nn ratR ratO one_nn _)
  have x0 := ExpProdTail.nn_add ratR ratO (ratO.mul_nonneg _ _ ht0 b0) hs
  have w := wil_su2 H0 β hβ j m
  have g := ExpGain.ex_gain _ x0 n d hr
  rw [he, hn] at g
  have fnn : ∀ z : Nat, ratO.le ratR.zero (qN z) := fun z => by
    rw [← HaarPos.cN_q]
    exact B2Box.cN_nn ratR ratO one_nn z
  have hz : ratO.le (PolyJensen.E ratR (ratR.add (ratR.mul t (ratR.mul β (cN ratR (plaqL H0).length))) s) (2 * m + 2))
      ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).I (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)) (Yc SU2 H0 β) (2 * m + 2))) := by
    rw [z_eq SU2 haarSU2 HaarOKSU2.haar_ok H0 β]
    refine ratO.le_trans _ _ _ ?_ w
    rw [ExpGain.E_ex, ExpGain.E_ex]
    have e0 := ExpGain.ex_nn (2 * m + 2) _ x0
    have M0 : ratO.le ratR.zero (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nLinks H0)) := by
      have p : YMChain.Pos ratR ratO (cN ratR (2 ^ d)) := SU2CharExp.pos_of_ge_one ratR ratO one_nn ExpRat.one_ne _ (two_pos d)
      exact B2Box.nn_cancel ratR ratO _ _ p (ratO.le_trans _ _ _ one_nn hM)
    have a1 := ExpProdTail.mul_le_l ratR ratO _ e0 hM
    have a2 := ratO.mul_le_mul_right _ _ _ g M0
    have a3 := ExpProdTail.mul_le_l ratR ratO _ (fnn (factN (2 * m + 2))) (ratO.le_trans _ _ _ (ratO.le_trans _ _ _ a1 (R2aAbs.leq ratR ratO _ _ (by
      generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nLinks H0) = u
      generalize cN ratR (2 ^ d) = v
      generalize ExpGain.ex (2 * m + 2) _ = y
      lib_ring))) a2)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ a3 (R2aAbs.leq ratR ratO _ _ ?_))
    · generalize ExpGain.ex (2 * m + 2) _ = y
      generalize qN (factN (2 * m + 2)) = v
      lib_ring
    · generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nLinks H0) = u
      generalize ExpGain.ex (2 * m + 2) _ = y
      generalize qN (factN (2 * m + 2)) = v
      lib_ring
  have q := PeakMean.mean_low ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)) one_nn ExpRat.one_ne t ht ht0 _ s hs (Yc SU2 H0 β)
    (bd_Y SU2 haarSU2 HaarOKSU2.haar_ok H0 β hN hβ) m hz
  rw [z_eq SU2 haarSU2 HaarOKSU2.haar_ok H0 β,
    (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).I_ext ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).mul (Yc SU2 H0 β) (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)) (Yc SU2 H0 β) (2 * m + 1)))
      ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).mul ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).const β)
        ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).mul (wilsonSumG SU2 H0)
          (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)) (Yc SU2 H0 β) (2 * m + 1)))) (fun c => by
      have a1 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).ev_mul (Yc SU2 H0 β) (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)) (Yc SU2 H0 β) (2 * m + 1)) c
      have a2 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).ev_mul ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).const β) ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).mul (wilsonSumG SU2 H0) (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)) (Yc SU2 H0 β) (2 * m + 1))) c
      have a3 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).ev_mul (wilsonSumG SU2 H0) (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)) (Yc SU2 H0 β) (2 * m + 1)) c
      have e : (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).ev (Yc SU2 H0 β) c =
          ratR.mul ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).ev ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).const β) c)
            ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).ev (wilsonSumG SU2 H0) c) :=
        (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).ev_mul ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).const β) (wilsonSumG SU2 H0) c
      rw [a1, a2, a3, e]
      exact ratR.mul_assoc _ _ _),
    (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H0)).I_smul, z_eqF SU2 haarSU2 HaarOKSU2.haar_ok H0 β] at q
  obtain ⟨f, hf⟩ := fact_pos (2 * m + 1)
  have p : YMChain.Pos ratR ratO (qN (factN (2 * m + 1))) := by
    rw [hf, ← HaarPos.cN_q]
    exact SU2CharExp.pos_of_ge_one ratR ratO one_nn ExpRat.one_ne _ (Nat.succ_le_succ (Nat.zero_le _))
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ p
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ q) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize qN (factN (2 * m + 1)) = f'
  generalize ZNG SU2 haarSU2 H0 β (mpC oneQ) (2 * m + 1) = z1
  generalize ZNG SU2 haarSU2 H0 β (wilsonSumG SU2 H0) (2 * m + 1) = z2
  lib_ring

end ActMean

#print axioms ActMean.z_eqF
#print axioms ActMean.bd_Y
#print axioms ActMean.act_mean
