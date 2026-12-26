/-
  ym/ActBound — T45, UV2 step (d): the mean of the Wilson action of SU(2) with every parameter explicit.
    mL_low       1 ≤ 2^(2 u L) M^L when 2k+1 ≤ 2^u, M = ∫ w^(2k)
    act_bound    **β (P Z(1) − Z(W)) ≤ 2 (β P · 96/(4k+6) + 2 u L + 1) Z(1)**, P plaquettes, L links, k = j + 23, 2k+1 ≤ 2^u,
                 for the truncated sums of order 2m+1 as soon as 2 β P ≤ n + 1, n + 2uL + 1 = 2m + 2
  With k of the order of β the mean of Σ_p (1 − w_p) is at most of order (links) (1 + log β) / β, uniformly in the volume.
  Lean 4 core only, no axioms.
-/
import ym.ActMean

namespace ActBound

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact LinkIntegral SU2Char LinkW WilsonMatch WilPart

theorem pow_mul_succ (v L : Nat) : 2 ^ (v * (L + 1)) = 2 ^ (v * L) * 2 ^ v := by
  have a : ∀ x y : Nat, 2 ^ (x + y) = 2 ^ x * 2 ^ y := fun x y => by
    induction y with
    | zero => exact (Nat.mul_one _).symm
    | succ y ih =>
      show 2 ^ (x + y) * 2 = 2 ^ x * (2 ^ y * 2)
      rw [ih]
      lib_nat
  exact a (v * L) v

theorem pow_two_mul (u : Nat) : 2 ^ (2 * u) = 2 ^ u * 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    show 2 ^ (2 * u) * 2 * 2 = 2 ^ u * 2 * (2 ^ u * 2)
    rw [ih]
    lib_nat

/-- the peaked integral ∫ w^(2k) -/
def Mk (k : Nat) : Q := haarSU2 (w0p 2 (2 * k))

theorem one_low (k u : Nat) (h : 2 * k + 1 ≤ 2 ^ u) : ratO.le ratR.one (ratR.mul (cN ratR (2 ^ (2 * u))) (Mk k)) ∧ ratO.le ratR.zero (Mk k) := by
  have a := m_low k
  have p : YMChain.Pos ratR ratO (cN ratR ((2 * k + 1) * (2 * k + 1))) := SU2CharExp.pos_of_ge_one ratR ratO one_nn ExpRat.one_ne _
    (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le (2 * k))) (Nat.succ_le_succ (Nat.zero_le (2 * k))))
  rw [← HaarPos.cN_q] at a
  have nn : ratO.le ratR.zero (Mk k) := B2Box.nn_cancel ratR ratO _ _ p (ratO.le_trans _ _ _ one_nn a)
  refine ⟨ratO.le_trans _ _ _ a (ratO.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono ratR ratO one_nn _ _ ?_) nn), nn⟩
  rw [pow_two_mul]
  exact Nat.mul_le_mul h h

/-- **the integrals of all links together cost 2^(2uL)** -/
theorem mL_low (k u : Nat) (h : 2 * k + 1 ≤ 2 ^ u) : ∀ L, ratO.le ratR.one (ratR.mul (cN ratR (2 ^ (2 * u * L))) (pwR ratR (Mk k) L))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.one = ratR.mul (ratR.add ratR.one ratR.zero) ratR.one
    lib_ring)
  | L + 1 => by
    have a := one_low k u h
    have ih := mL_low k u h L
    have nn := ratO.le_trans _ _ _ one_nn a.1
    have b := ratO.mul_le_mul_right _ _ _ ih nn
    refine ratO.le_trans _ _ _ a.1 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)))
    · generalize ratR.mul (cN ratR (2 ^ (2 * u))) (Mk k) = x
      lib_ring
    · rw [pow_mul_succ, SU2CharExp.cN_mul]
      show _ = ratR.mul _ (ratR.mul (pwR ratR (Mk k) L) (Mk k))
      generalize cN ratR (2 ^ (2 * u * L)) = x
      generalize cN ratR (2 ^ (2 * u)) = y
      generalize pwR ratR (Mk k) L = z
      generalize Mk k = w
      lib_ring

/-- **the mean of the Wilson action of SU(2), every parameter explicit** -/
theorem act_bound (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j u m n : Nat) (hu : 2 * (j + 23) + 1 ≤ 2 ^ u)
    (hn : n + (2 * u * nLinks H0 + 1) = 2 * m + 2)
    (hs : ratO.le (ratR.add (ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (loss j)) (cN ratR (2 * u * nLinks H0 + 1)))
      (ratR.mul LinkWSU2.hq (ratR.mul β (cN ratR (plaqL H0).length))))
    (hr : ratO.le (ratR.add (ratR.mul β (cN ratR (plaqL H0).length)) (ratR.mul β (cN ratR (plaqL H0).length))) (cN ratR (n + 1))) :
    ratO.le (ratR.add (ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (ZNG SU2 haarSU2 H0 β (mpC oneQ) (2 * m + 1)))
        (ratR.neg (ratR.mul β (ZNG SU2 haarSU2 H0 β (wilsonSumG SU2 H0) (2 * m + 1)))))
      (ratR.mul (ratR.add (ratR.add (ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (loss j)) (cN ratR (2 * u * nLinks H0 + 1)))
          (ratR.add (ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (loss j)) (cN ratR (2 * u * nLinks H0 + 1))))
        (ZNG SU2 haarSU2 H0 β (mpC oneQ) (2 * m + 1))) := by
  have b0 : ratO.le ratR.zero (ratR.mul β (cN ratR (plaqL H0).length)) := ratO.mul_nonneg _ _ hβ (B2Box.cN_nn ratR ratO one_nn _)
  have l0 : ratO.le ratR.zero (loss j) := by
    have p : YMChain.Pos ratR ratO (cN ratR (4 * j + 98)) := SU2CharExp.pos_of_ge_one ratR ratO one_nn ExpRat.one_ne _ (Nat.succ_le_succ (Nat.zero_le _))
    apply B2Box.nn_cancel ratR ratO _ _ p
    rw [HaarPos.cN_q, loss_mul, ← HaarPos.cN_q]
    exact B2Box.cN_nn ratR ratO one_nn 96
  have d0 := B2Box.cN_nn ratR ratO one_nn (2 * u * nLinks H0 + 1)
  have bl := ratO.mul_nonneg _ _ b0 l0
  have t := LinkWSU2.hq2
  have M := mL_low (j + 23) u hu (nLinks H0)
  have s0 := UVRec.to_sub ratR ratO _ _ hs
  have a := ActMean.act_mean H0 β hβ j m n (2 * u * nLinks H0) hn LinkWSU2.hq _ t LinkWSU2.hq_nn s0 (by
    generalize cN ratR (2 * u * nLinks H0 + 1) = d
    generalize loss j = l
    generalize ratR.mul β (cN ratR (plaqL H0).length) = b
    generalize LinkWSU2.hq = q at t ⊢
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add q q) b) (ratR.neg (ratR.mul b l))) (by lib_ring) ?_
    rw [t]
    lib_ring) (by
    refine ratO.le_trans _ _ _ ?_ hr
    have y := UVRec.nn_add ratR ratO _ _ bl d0
    have y2 := UVRec.nn_add ratR ratO _ _ y y
    apply VThetaLo.le_of_sub_nn ratR ratO
    refine ratO.le_trans _ _ _ y2 (R2aAbs.leq ratR ratO _ _ ?_)
    generalize cN ratR (2 * u * nLinks H0 + 1) = d
    generalize loss j = l
    generalize ratR.mul β (cN ratR (plaqL H0).length) = b
    generalize LinkWSU2.hq = q at t ⊢
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one ratR.one) b) (ratR.add (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add q q)) b))
      (ratR.add (ratR.add (ratR.mul b l) d) (ratR.add (ratR.mul b l) d)))) ?_ ?_
    · rw [t]
      lib_ring
    · lib_ring) M
  apply VThetaLo.le_of_sub_nn ratR ratO
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize ZNG SU2 haarSU2 H0 β (mpC oneQ) (2 * m + 1) = z1
  generalize ZNG SU2 haarSU2 H0 β (wilsonSumG SU2 H0) (2 * m + 1) = z2
  generalize cN ratR (2 * u * nLinks H0 + 1) = d
  generalize loss j = l
  generalize ratR.mul β (cN ratR (plaqL H0).length) = b
  generalize LinkWSU2.hq = q at t ⊢
  refine Eq.trans (b := ratR.add (ratR.mul β z2) (ratR.neg (ratR.mul (ratR.add (ratR.mul (ratR.add q q) b) (ratR.neg (ratR.add (ratR.add (ratR.mul b l) d) (ratR.add (ratR.mul b l) d)))) z1))) (by lib_ring) ?_
  rw [t]
  lib_ring

end ActBound

#print axioms ActBound.mL_low
#print axioms ActBound.act_bound
