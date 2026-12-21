/-
  lib/acc/AccValM.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the most-significant-first value
  of a word is below 2^length (valM_lt), so cutting valM jb at the witness length 2^|jb| never acts (valM_ble:
  Nat.ble (valM jb + 1) (2^|jb|) = true); for cube words, valM (getW (cube m) j) < 2^m (valM_cube_lt).
    bv_le, valM_lt, valM_ble, valM_cube_lt
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWitLen

namespace LibAccValM
open LibAccLBridge LibAccEncLenA LibAccEwSplit LibAccEncGBit

theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> decide

theorem valM_lt : ∀ l : List Bool, valM l < 2 ^ l.length
  | [] => Nat.succ_pos 0
  | b :: l => by
    show bv b * 2 ^ l.length + valM l < 2 ^ (l.length + 1)
    have h := valM_lt l
    have e : 2 ^ (l.length + 1) = 2 ^ l.length + 2 ^ l.length := by
      show 2 ^ l.length * 2 = _; generalize 2 ^ l.length = a; lib_nat
    rw [e]
    exact Nat.add_lt_add_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul (bv_le b) (Nat.le_refl _))
      (Nat.le_of_eq (Nat.one_mul _))) h

theorem valM_ble (l : List Bool) : Nat.ble (valM l + 1) (2 ^ l.length) = true :=
  ble_of_le _ _ (valM_lt l)

theorem valM_cube_lt (m j : Nat) (hj : j < 2 ^ m) : valM (getW (cube m) j) < 2 ^ m := by
  rw [valM_cube m j hj]; exact hj

end LibAccValM

#print axioms LibAccValM.bv_le
#print axioms LibAccValM.valM_lt
#print axioms LibAccValM.valM_ble
#print axioms LibAccValM.valM_cube_lt
