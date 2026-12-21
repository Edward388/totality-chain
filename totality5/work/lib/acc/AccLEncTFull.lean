/-
  lib/acc/AccLEncTFull.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the L′ input on the
  intended instances. |advB A y0| = |A| (len_advB); the j-th cube word of m bits has length m; so for
  u = preT t |F| 2^(t+1) (F tables) (tabA q G) K A (advB A y0) ++ getW (cube m) j with |A| ≤ |F|, entries ≤ |F|
  and j < 2^m: |u| ≤ 2 (t + 2^(t+1) + 2^q + K + |F|) + m + 22 (|F|+1)^3 (len_uT_full).
    len_advB, len_uT_full
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLEncT

namespace LibAccLEncTFull
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccFieldTable LibKumTower LibAccLBitAdv LibAccLEncT
open LibAccTabRestrict LibAccLBridge LibAccHardExists LibAccEncGBit LibAccLChk

theorem len_advB (y0 : List Bool) : ∀ A : List Nat, (advB A y0).length = A.length
  | [] => rfl
  | _ :: A => congrArg Nat.succ (len_advB y0 A)

section
variable {R : Type} (F : FFData R)

/-- **Input length on the intended instances.** -/
theorem len_uT_full (t q m : Nat) (G : AF) (K : Nat) (A : List Nat) (y0 : List Bool) (j : Nat)
    (hA : A.length ≤ F.els.length) (hAe : ∀ a, a ∈ A → a ≤ F.els.length) (hj : j < 2 ^ m) :
    (preT t F.els.length (2 ^ (t + 1)) (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero)
      (enc F F.K.one) (tabA q G) K A (advB A y0) ++ getW (cube m) j).length ≤
      2 * (t + 2 ^ (t + 1) + 2 ^ q + K + F.els.length) + m +
        22 * ((F.els.length + 1) * (F.els.length + 1) * (F.els.length + 1)) := by
  have h := len_uT_poly F t (2 ^ (t + 1)) (tabA q G) K A (advB A y0) (getW (cube m) j) hA hAe
  rw [len_tabA, len_advB, len_getW_cube m j hj] at h
  refine Nat.le_trans h (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2)
    (Nat.add_le_add_left hA _)) _) _)

end

end LibAccLEncTFull

#print axioms LibAccLEncTFull.len_advB
#print axioms LibAccLEncTFull.len_uT_full
