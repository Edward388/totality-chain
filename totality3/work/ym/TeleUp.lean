/-
  ym/TeleUp — T45, G56e-4b: the upper half of the telescoping sandwich (TeleAM is the lower half).
    uk_nn    U(k) = (1 − y²)[2(k+1)y^{2k+1} + C_k(1 − y)²] − (1 − y^{4k+4}) ≥ 0,   C_k = (k+1)(2k+1)²,
             by U(0) = 0 and U(k+1) = y²U(k) + (1 − y²)[C_k(1 − y²)(1−y)² + 8(k+1)²(1−y)² + ((2k+3)²(1−y)² − (1 − y^{2k+3})²)]
             (the last bracket ≥ 0 by Bernoulli 1 − y^{2k+3} ≤ (2k+3)(1 − y))
    tele_up  y^{k²} − y^{(k+2)²} ≤ (1 − y²)[2(k+1)y^{(k+1)²} + C_k(1 − y)²y^{k²}]
  Lean 4 core only, no axioms.
-/
import ym.TeleAM
import ym.ThetaLow

namespace TeleUp

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Ck (k : Nat) : Nat := (k + 1) * (2 * k + 1) * (2 * k + 1)

def U (y : R) (k : Nat) : R :=
  K.add (K.mul (K.add K.one (K.neg (K.mul y y)))
      (K.add (K.mul (cN K (2 * (k + 1))) (pwR K y (2 * k + 1)))
        (K.mul (cN K (Ck k)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))))
    (K.neg (K.add K.one (K.neg (pwR K y (4 * k + 4)))))

theorem ck_succ (k : Nat) : Ck (k + 1) = Ck k + (2 * k + 3) * (2 * k + 3) + 8 * (k + 1) * (k + 1) := by
  unfold Ck; lib_nat

theorem uk_nn (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    ∀ k, O.le K.zero (U K y k)
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.zero = K.add (K.mul (K.add K.one (K.neg (K.mul y y)))
      (K.add (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul K.one y))
        (K.mul (K.add K.one K.zero) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))))
      (K.neg (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one y) y) y) y))))
    lib_ring
  | k + 1 => by
    have ih := uk_nn h1 y hy0 hy1 k
    have nn := fun j => SU2CharExp.cN_nn K O h1 j
    have yy1 : O.le (K.mul y y) K.one :=
      O.le_trans _ _ _ (O.mul_le_mul_right _ _ y hy1 hy0) (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.one_mul y)) hy1)
    have u := AltSum.le_sub K O K.one (K.mul y y) yy1
    have v := AltSum.le_sub K O K.one y hy1
    have s0 := O.mul_nonneg _ _ v v
    -- B = 1 − y^{2k+3}, 0 ≤ B ≤ (2k+3)(1 − y)
    have P3 : pwR K y (2 * k + 3) = K.mul (pwR K y (2 * k + 1)) (K.mul y y) := by
      rw [DiagStep.pw_split K y (2 * k + 1) 2 (2 * k + 3) (by lib_nat)]
      show K.mul (pwR K y (2 * k + 1)) (K.mul (K.mul K.one y) y) = _; lib_ring
    have B0 := AltSum.le_sub K O K.one _ (Tail.pw_le_one K O h1 y hy0 hy1 (2 * k + 3))
    have bB := ThetaLow.bern K O h1 y hy0 hy1 (2 * k + 3)
    have Bt : O.le (K.add K.one (K.neg (pwR K y (2 * k + 3)))) (K.mul (cN K (2 * k + 3)) (K.add K.one (K.neg y))) := by
      have s := O.add_le_add _ _ _ _ bB (O.le_refl (K.add (K.mul (cN K (2 * k + 3)) (K.add K.one (K.neg y))) (K.neg (pwR K y (2 * k + 3)))))
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
      · generalize pwR K y (2 * k + 3) = p; generalize cN K (2 * k + 3) = t; lib_ring
      · generalize pwR K y (2 * k + 3) = p; generalize cN K (2 * k + 3) = t; lib_ring
    have sq := SecondRingAlg.sq_mono K O _ _ B0 Bt
    have X3 := AltSum.le_sub K O _ _ sq
    have X1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn (Ck k)) u) s0
    have X2 := O.mul_nonneg _ _ (nn (8 * (k + 1) * (k + 1))) s0
    have br := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ X1 X2) X3
    have tot := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hy0 hy0) ih) (O.mul_nonneg _ _ u br)
    refine O.le_trans _ _ _ tot (N0Close.le_eq K O _ _ ?_)
    unfold U
    rw [ck_succ, DiagStep.cN_sum K (Ck k + (2 * k + 3) * (2 * k + 3)) (8 * (k + 1) * (k + 1)) _ rfl,
      DiagStep.cN_sum K (Ck k) ((2 * k + 3) * (2 * k + 3)) _ rfl, SU2CharExp.cN_mul K (2 * k + 3) (2 * k + 3), P3,
      DiagStep.pw_split K y (4 * k + 4) 4 (4 * (k + 1) + 4) (by lib_nat),
      DiagStep.pw_split K y (2 * k + 1) 2 (2 * (k + 1) + 1) (by lib_nat),
      DiagStep.pw_split K y (2 * k + 1) (2 * k + 3) (4 * k + 4) (by lib_nat), P3,
      DiagStep.cN_sum K (2 * (k + 1)) 2 (2 * (k + 1 + 1)) (by lib_nat)]
    show _ = K.add (K.mul (K.add K.one (K.neg (K.mul y y)))
      (K.add (K.mul (K.add (cN K (2 * (k + 1))) (K.add K.one (K.add K.one K.zero)))
          (K.mul (pwR K y (2 * k + 1)) (K.mul (K.mul K.one y) y)))
        (K.mul (K.add (K.add (cN K (Ck k)) (K.mul (cN K (2 * k + 3)) (cN K (2 * k + 3)))) (cN K (8 * (k + 1) * (k + 1))))
          (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))))
      (K.neg (K.add K.one (K.neg (K.mul (K.mul (pwR K y (2 * k + 1)) (K.mul (pwR K y (2 * k + 1)) (K.mul y y)))
        (K.mul (K.mul (K.mul (K.mul K.one y) y) y) y)))))
    generalize pwR K y (2 * k + 1) = P; generalize cN K (2 * (k + 1)) = c; generalize cN K (Ck k) = C
    generalize cN K (2 * k + 3) = t; generalize cN K (8 * (k + 1) * (k + 1)) = e
    ring_z

/-- **upper telescoping bound** -/
theorem tele_up (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (k : Nat) :
    O.le (K.add (pwR K y (k * k)) (K.neg (pwR K y ((k + 2) * (k + 2)))))
      (K.mul (K.add K.one (K.neg (K.mul y y)))
        (K.add (K.mul (cN K (2 * (k + 1))) (pwR K y ((k + 1) * (k + 1))))
          (K.mul (cN K (Ck k)) (K.mul (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))) (pwR K y (k * k)))))) := by
  have t := O.mul_nonneg _ _ (AreaLower.pw_nn K O y hy0 h1 (k * k)) (uk_nn K O h1 y hy0 hy1 k)
  apply DiagCIg.le_of_sub K O
  refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
  unfold U
  rw [DiagStep.pw_split K y (k * k) (2 * k + 1) ((k + 1) * (k + 1)) (by lib_nat),
    DiagStep.pw_split K y (k * k) (4 * k + 4) ((k + 2) * (k + 2)) (by lib_nat)]
  generalize pwR K y (k * k) = a; generalize pwR K y (2 * k + 1) = b; generalize pwR K y (4 * k + 4) = c
  generalize cN K (2 * (k + 1)) = n; generalize cN K (Ck k) = C
  lib_ring

end TeleUp

#print axioms TeleUp.ck_succ
#print axioms TeleUp.uk_nn
#print axioms TeleUp.tele_up
