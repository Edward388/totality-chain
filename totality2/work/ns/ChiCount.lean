/-
  ns/ChiCount.lean — T37 goal G795cnB2-S6d (the low-mode constant of ns/TriadSplit): the number C_L of box modes with
  |p|_inf <= L, written as the sum of the low indicator chi L over box R, is at most (2L + 1)^3, uniformly in R:
      sum_{k in box R} chi L k  <=  (2L + 1)^3                                              (chi_box)
  through chi_sum (the indicator sum is the length of ModeCount.flt) and ModeCount.cnt_cube with BoxPw.box_pw.
    chi_sum, chi_box
  Lean 4 core plus ns/TriadSplit, ns/BoxPw. Proofs by hand.
-/
import ns.TriadSplit
import ns.BoxPw

namespace ChiCount
open LibRat LibRing GalerkinQ FlatV ModeCount TriadSplit

local notation "A" => ratR.add
local notation "N" => ratR.neg

/-- The indicator sum counts the low modes. -/
theorem chi_sum (L : Nat) : ∀ l : List K3, lsumK (chi L) l = castN ratR (flt L l).length
  | [] => rfl
  | k :: l => by
    show A (chi L k) (lsumK (chi L) l) = castN ratR (cond (Nat.ble (nrm k) L) (k :: flt L l) (flt L l)).length
    cases hb : Nat.ble (nrm k) L with
    | true =>
      rw [chi_lo L k hb, chi_sum L l]
      all_goals rfl
    | false =>
      rw [chi_hi L k hb, chi_sum L l]
      show A ratR.zero (castN ratR (flt L l).length) = castN ratR (flt L l).length
      generalize castN ratR (flt L l).length = X
      lib_ring

/-- **C_L <= (2L + 1)^3, uniformly in R.** -/
theorem chi_box (R L : Nat) :
    ratPos.nn (A (castN ratR ((2 * L + 1) * ((2 * L + 1) * (2 * L + 1)))) (N (lsumK (chi L) (box R)))) := by
  rw [chi_sum, flt_len]
  exact StretchSq.nn_of_le _ _ (RatModel.cast_mono ratR RatModel.ratOrd.toCone _ _
    (cnt_cube (box R) (BoxPw.box_pw R) L))

end ChiCount

#print axioms ChiCount.chi_sum
#print axioms ChiCount.chi_box
