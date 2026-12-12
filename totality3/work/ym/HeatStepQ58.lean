/-
  ym/HeatStepQ58 — T45, G58 (wider range for one heat Migdal–Kadanoff step): the hypotheses of
  SecondRingStep.heat_step (4Q³ ≤ 1 and 108Q¹⁰ + 384Q⁴ ≤ 64) follow from 0 ≤ Q and 8Q ≤ 5, so one heat
  step does not increase u for every Q ∈ [0, 5/8] and every truncation (HeatStepQ6 had Q ≤ 3/5).
  Lean 4 core only, no axioms.
-/
import ym.HeatStepQ6

namespace HeatStepQ58

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem cm (a b : Nat) : K.mul (cN K a) (cN K b) = cN K (a * b) := (SU2CharExp.cN_mul K a b).symm

theorem conds (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h8 : O.le (K.mul (cN K 8) Q) (cN K 5)) :
    O.le Q K.one ∧ O.le (K.mul (cN K 4) (pwR K Q 3)) K.one ∧
    O.le (K.add (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 384) (pwR K Q 4))) (cN K 64) := by
  have n := fun k => SU2CharExp.cN_nn K O h1 k
  have cancel := fun (a b : R) (k : Nat) (h : O.le (K.mul a (cN K (k + 1))) (K.mul b (cN K (k + 1)))) =>
    O.pos_cancel a b (cN K (k + 1)) (n (k + 1)) (GridQ.cN_pos K O h1 h10 k) h
  -- Q ≤ 1
  have hQ1 : O.le Q K.one := cancel Q K.one 7 (by
    rw [K.mul_comm Q, show K.mul K.one (cN K 8) = cN K 8 by lib_ring]
    exact O.le_trans _ _ _ h8 (SU2CharExp.cN_mono K O h1 5 8 (by decide)))
  have qq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  -- 64 Q² ≤ 25, hence 5 Q² ≤ 2
  have s2 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (n 8) hQ0) h8
  have q2 : O.le (K.mul (cN K 5) (K.mul Q Q)) (cN K 2) := cancel _ _ 63 (by
    have t := O.mul_le_mul_right _ _ (cN K 5) s2 (n 5)
    rw [show K.mul (K.mul (K.mul (cN K 8) Q) (K.mul (cN K 8) Q)) (cN K 5) = K.mul (K.mul (cN K 5) (K.mul Q Q)) (cN K 64) by
      unfold cN; lib_ring, show K.mul (K.mul (cN K 5) (cN K 5)) (cN K 5) = cN K 125 by unfold cN; lib_ring] at t
    exact O.le_trans _ _ _ t (by
      rw [cm K 2 64]
      exact SU2CharExp.cN_mono K O h1 125 128 (by decide)))
  -- 4Q³ ≤ 1: (8Q)(5Q²) ≤ 10
  have c3 : O.le (K.mul (cN K 4) (pwR K Q 3)) K.one := cancel _ _ 9 (by
    have a := O.mul_le_mul_right _ _ (K.mul (cN K 5) (K.mul Q Q)) h8 (O.mul_nonneg _ _ (n 5) qq0)
    have b := O.mul_le_mul_right _ _ (cN K 5) q2 (n 5)
    rw [K.mul_comm (cN K 5) (K.mul (cN K 5) (K.mul Q Q))] at a
    have ab := O.le_trans _ _ _ a b
    rw [show K.mul (K.mul (cN K 8) Q) (K.mul (cN K 5) (K.mul Q Q)) = K.mul (K.mul (cN K 4) (pwR K Q 3)) (cN K 10) by
          show _ = K.mul (K.mul (cN K 4) (K.mul (K.mul (K.mul K.one Q) Q) Q)) (cN K 10); unfold cN; lib_ring,
      show K.mul (cN K 2) (cN K 5) = cN K 10 by unfold cN; lib_ring] at ab
    rw [show K.mul K.one (cN K 10) = cN K 10 by lib_ring]
    exact ab)
  -- 25 Q⁴ ≤ 4
  have s4 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (n 5) qq0) q2
  have q4 : O.le (K.mul (cN K 25) (pwR K Q 4)) (cN K 4) := by
    rw [show K.mul (K.mul (cN K 5) (K.mul Q Q)) (K.mul (cN K 5) (K.mul Q Q)) = K.mul (cN K 25) (pwR K Q 4) by
      show _ = K.mul (cN K 25) (K.mul (K.mul (K.mul (K.mul K.one Q) Q) Q) Q); unfold cN; lib_ring,
      show K.mul (cN K 2) (cN K 2) = cN K 4 by unfold cN; lib_ring] at s4
    exact s4
  have p4 := AreaLower.pw_nn K O Q hQ0 h1 4
  -- 16 Q⁶ ≤ 1, so 16 Q¹⁰ ≤ Q⁴ and 108 Q¹⁰ ≤ 7 Q⁴
  have s6 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (n 4) (AreaLower.pw_nn K O Q hQ0 h1 3)) c3
  rw [show K.mul (K.mul (cN K 4) (pwR K Q 3)) (K.mul (cN K 4) (pwR K Q 3)) = K.mul (cN K 16) (pwR K Q 6) by
    rw [show (6 : Nat) = 3 + 3 from rfl, HeatStepQ6.pw2']; unfold cN; lib_ring, K.one_mul] at s6
  have e1 := O.mul_le_mul_right _ _ (pwR K Q 4) s6 p4
  rw [K.one_mul, show K.mul (K.mul (cN K 16) (pwR K Q 6)) (pwR K Q 4) = K.mul (cN K 16) (pwR K Q 10) by
    rw [show (10 : Nat) = 6 + 4 from rfl, HeatStepQ6.pw2']; lib_ring] at e1
  have t10 : O.le (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 7) (pwR K Q 4)) := cancel _ _ 15 (by
    have a := O.mul_le_mul_right _ _ (cN K 108) e1 (n 108)
    have b := O.mul_le_mul_right _ _ (pwR K Q 4) (SU2CharExp.cN_mono K O h1 108 112 (by decide)) p4
    rw [K.mul_comm (pwR K Q 4) (cN K 108)] at a
    have ab := O.le_trans _ _ _ a b
    rw [show K.mul (K.mul (cN K 16) (pwR K Q 10)) (cN K 108) = K.mul (K.mul (cN K 108) (pwR K Q 10)) (cN K 16) by lib_ring,
      show cN K 112 = K.mul (cN K 7) (cN K 16) from (cm K 7 16).symm,
      show K.mul (K.mul (cN K 7) (cN K 16)) (pwR K Q 4) = K.mul (K.mul (cN K 7) (pwR K Q 4)) (cN K 16) by lib_ring] at ab
    exact ab)
  refine ⟨hQ1, c3, ?_⟩
  -- 108 Q¹⁰ + 384 Q⁴ ≤ 391 Q⁴ ≤ 64 (25 · 391 Q⁴ ≤ 1564 ≤ 1600)
  have s := O.add_le_add _ _ _ _ t10 (O.le_refl (K.mul (cN K 384) (pwR K Q 4)))
  rw [show K.add (K.mul (cN K 7) (pwR K Q 4)) (K.mul (cN K 384) (pwR K Q 4)) = K.mul (K.add (cN K 7) (cN K 384)) (pwR K Q 4) by
    lib_ring, ← cN_add] at s
  refine O.le_trans _ _ _ s (cancel _ _ 24 ?_)
  have a := O.mul_le_mul_right _ _ (cN K (7 + 384)) q4 (n _)
  rw [show K.mul (K.mul (cN K 25) (pwR K Q 4)) (cN K (7 + 384)) = K.mul (K.mul (cN K (7 + 384)) (pwR K Q 4)) (cN K 25) by lib_ring,
    cm K 4 (7 + 384)] at a
  refine O.le_trans _ _ _ a ?_
  rw [cm K 64 25]
  exact SU2CharExp.cN_mono K O h1 (4 * (7 + 384)) (64 * 25) (by decide)

/-- **one heat step for every Q ∈ [0, 5/8]** -/
theorem heat_step_58 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h8 : O.le (K.mul (cN K 8) Q) (cN K 5)) (L N K' : Nat) :
    O.le (co K (MigdalCone.decM K O F 0 (SecondRingStep.cl (fun n => MigdalCone.cgc K
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N)
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N) n) 0 (K' + 2))) 1)
      (K.mul (K.mul (cN K 2) (pwR K Q 6)) (co K (MigdalCone.decM K O F 0 (SecondRingStep.cl (fun n => MigdalCone.cgc K
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N)
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N) n) 0 (K' + 2))) 0)) := by
  obtain ⟨hQ1, c3, hq⟩ := conds K O h1 h10 Q hQ0 h8
  exact SecondRingStep.heat_step K O F h1 h10 Q hQ0 hQ1 c3 hq L N K'

end HeatStepQ58

#print axioms HeatStepQ58.cm
#print axioms HeatStepQ58.conds
#print axioms HeatStepQ58.heat_step_58
