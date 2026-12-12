/-
  ym/HeatStepQ6 — T45, G48 at Q ≤ 3/5: the hypotheses of SecondRingStep.heat_step (4Q³ ≤ 1 and
  108Q¹⁰ + 384Q⁴ ≤ 64) follow from 0 ≤ Q and 5Q ≤ 3, so one heat Migdal–Kadanoff step does not increase u
  for every Q ∈ [0, 3/5] and every truncation. Lean 4 core only, no axioms.
-/
import ym.SecondRingStep

namespace HeatStepQ6

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem pw2' (Q : R) (a b : Nat) : pwR K Q (a + b) = K.mul (pwR K Q a) (pwR K Q b) := GKS.pwR_add K Q a b

theorem conds (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) :
    O.le Q K.one ∧ O.le (K.mul (cN K 4) (pwR K Q 3)) K.one ∧
    O.le (K.add (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 384) (pwR K Q 4))) (cN K 64) := by
  have n := fun k => SU2CharExp.cN_nn K O h1 k
  have cancel := fun (a b : R) (k : Nat) (h : O.le (K.mul a (cN K (k + 1))) (K.mul b (cN K (k + 1)))) =>
    O.pos_cancel a b (cN K (k + 1)) (n (k + 1)) (GridQ.cN_pos K O h1 h10 k) h
  -- Q ≤ 1: 5Q ≤ 3 ≤ 5
  have hQ1 : O.le Q K.one := cancel Q K.one 4 (by
    rw [K.mul_comm Q, show K.mul K.one (cN K 5) = cN K 5 by lib_ring]
    exact O.le_trans _ _ _ h5 (SU2CharExp.cN_mono K O h1 3 5 (Nat.le_succ_of_le (Nat.le_succ 3))))
  -- 25 Q² ≤ 9, hence 8 Q² ≤ 3
  have s2 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (n 5) hQ0) h5
  have q2 : O.le (K.mul (cN K 8) (K.mul Q Q)) (cN K 3) := cancel _ _ 24 (by
    have t := O.mul_le_mul_right _ _ (cN K 8) s2 (n 8)
    rw [show K.mul (K.mul (K.mul (cN K 5) Q) (K.mul (cN K 5) Q)) (cN K 8) = K.mul (K.mul (cN K 8) (K.mul Q Q)) (cN K 25) by
      unfold cN; lib_ring, show K.mul (K.mul (cN K 3) (cN K 3)) (cN K 8) = cN K 72 by unfold cN; lib_ring] at t
    exact O.le_trans _ _ _ t (by
      rw [show K.mul (cN K 3) (cN K 25) = cN K 75 by unfold cN; lib_ring]
      exact SU2CharExp.cN_mono K O h1 72 75 (by decide)))
  have qq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  -- 4Q³ ≤ 1: (5Q)(8Q²) ≤ 9, 4·(40 Q³) ≤ 36 ≤ 40
  have c3 : O.le (K.mul (cN K 4) (pwR K Q 3)) K.one := cancel _ _ 39 (by
    have a := O.mul_le_mul_right _ _ (K.mul (cN K 8) (K.mul Q Q)) h5 (O.mul_nonneg _ _ (n 8) qq0)
    have b := O.mul_le_mul_right _ _ (cN K 3) q2 (n 3)
    rw [K.mul_comm (cN K 3) (K.mul (cN K 8) (K.mul Q Q))] at a
    have ab := O.le_trans _ _ _ a b
    have t := O.mul_le_mul_right _ _ (cN K 4) ab (n 4)
    rw [show K.mul (K.mul (K.mul (cN K 5) Q) (K.mul (cN K 8) (K.mul Q Q))) (cN K 4)
        = K.mul (K.mul (cN K 4) (pwR K Q 3)) (cN K 40) by
          show _ = K.mul (K.mul (cN K 4) (K.mul (K.mul (K.mul K.one Q) Q) Q)) (cN K 40); unfold cN; lib_ring,
      show K.mul (K.mul (cN K 3) (cN K 3)) (cN K 4) = cN K 36 by unfold cN; lib_ring] at t
    exact O.le_trans _ _ _ t (by
      rw [show K.mul K.one (cN K 40) = cN K 40 by lib_ring]
      exact SU2CharExp.cN_mono K O h1 36 40 (by decide)))
  -- 64 Q⁴ ≤ 9 and 7 Q⁴ ≤ 1
  have s4 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (n 8) qq0) q2
  have q4 : O.le (K.mul (cN K 64) (pwR K Q 4)) (cN K 9) := by
    rw [show K.mul (K.mul (cN K 8) (K.mul Q Q)) (K.mul (cN K 8) (K.mul Q Q)) = K.mul (cN K 64) (pwR K Q 4) by
      show _ = K.mul (cN K 64) (K.mul (K.mul (K.mul (K.mul K.one Q) Q) Q) Q); unfold cN; lib_ring,
      show K.mul (cN K 3) (cN K 3) = cN K 9 by unfold cN; lib_ring] at s4
    exact s4
  have p4 := AreaLower.pw_nn K O Q hQ0 h1 4
  have q4' : O.le (K.mul (cN K 7) (pwR K Q 4)) K.one := cancel _ _ 63 (by
    have t := O.mul_le_mul_right _ _ (cN K 7) q4 (n 7)
    rw [show K.mul (K.mul (cN K 64) (pwR K Q 4)) (cN K 7) = K.mul (K.mul (cN K 7) (pwR K Q 4)) (cN K 64) by lib_ring,
      show K.mul (cN K 9) (cN K 7) = cN K 63 by unfold cN; lib_ring] at t
    exact O.le_trans _ _ _ t (by
      rw [show K.mul K.one (cN K 64) = cN K 64 by lib_ring]; exact SU2CharExp.cN_mono K O h1 63 64 (Nat.le_succ 63)))
  -- 49 Q⁸ ≤ 1, 108 Q¹⁰ ≤ 108 Q⁸ ≤ 3
  have s8 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (n 7) p4) q4'
  rw [show K.mul (K.mul (cN K 7) (pwR K Q 4)) (K.mul (cN K 7) (pwR K Q 4)) = K.mul (cN K 49) (pwR K Q 8) by
    rw [show (8 : Nat) = 4 + 4 from rfl, pw2']; unfold cN; lib_ring, K.one_mul] at s8
  have p10 : O.le (pwR K Q 10) (pwR K Q 8) := SmallQ.pw_anti K O h1 Q hQ0 hQ1 8 2
  have t10 : O.le (K.mul (cN K 108) (pwR K Q 10)) (cN K 3) := by
    have a := O.mul_le_mul_right _ _ (cN K 108) p10 (n 108)
    rw [K.mul_comm (pwR K Q 10), K.mul_comm (pwR K Q 8)] at a
    refine O.le_trans _ _ _ a (cancel _ _ 48 ?_)
    have t := O.mul_le_mul_right _ _ (cN K 108) s8 (n 108)
    rw [show K.mul (K.mul (cN K 49) (pwR K Q 8)) (cN K 108) = K.mul (K.mul (cN K 108) (pwR K Q 8)) (cN K 49) by lib_ring,
      K.one_mul] at t
    exact O.le_trans _ _ _ t (by
      rw [show K.mul (cN K 3) (cN K 49) = cN K 147 by unfold cN; lib_ring]
      exact SU2CharExp.cN_mono K O h1 108 147 (by decide))
  -- 384 Q⁴ = 6 · 64 Q⁴ ≤ 54
  have t4 : O.le (K.mul (cN K 384) (pwR K Q 4)) (cN K 54) := by
    have t := O.mul_le_mul_right _ _ (cN K 6) q4 (n 6)
    rw [show K.mul (K.mul (cN K 64) (pwR K Q 4)) (cN K 6) = K.mul (cN K 384) (pwR K Q 4) by unfold cN; lib_ring,
      show K.mul (cN K 9) (cN K 6) = cN K 54 by unfold cN; lib_ring] at t
    exact t
  refine ⟨hQ1, c3, ?_⟩
  have := O.add_le_add _ _ _ _ t10 t4
  rw [show K.add (cN K 3) (cN K 54) = cN K 57 by unfold cN; lib_ring] at this
  exact O.le_trans _ _ _ this (SU2CharExp.cN_mono K O h1 57 64 (by decide))

/-- **one heat step for every Q ∈ [0, 3/5]** -/
theorem heat_step_35 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) (L N K' : Nat) :
    O.le (co K (MigdalCone.decM K O F 0 (SecondRingStep.cl (fun n => MigdalCone.cgc K
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N)
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N) n) 0 (K' + 2))) 1)
      (K.mul (K.mul (cN K 2) (pwR K Q 6)) (co K (MigdalCone.decM K O F 0 (SecondRingStep.cl (fun n => MigdalCone.cgc K
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N)
              (SecondRingStep.cl (SecondRingC1.C K (SecondRingC1.hH K Q) (L + 2)) 0 N) n) 0 (K' + 2))) 0)) := by
  obtain ⟨hQ1, c3, hq⟩ := conds K O h1 h10 Q hQ0 h5
  exact SecondRingStep.heat_step K O F h1 h10 Q hQ0 hQ1 c3 hq L N K'

end HeatStepQ6

#print axioms HeatStepQ6.pw2'
#print axioms HeatStepQ6.conds
#print axioms HeatStepQ6.heat_step_35
