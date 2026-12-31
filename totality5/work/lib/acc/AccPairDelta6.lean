/-
  lib/acc/AccPairDelta6.lean — T46 shared library, P vs NP cell 5' (round 1232, mod-6 top bridge).
  For depth-2 MOD_6 circuits whose top reads the number of gates on modulo 6 (the W66 top), computing the second
  count bit: two_step6 (counts of ones differing by 2 give different gate counts mod 6) and pair_delta6 (for a pair
  read by no common gate the corner counts are additive and the diagonal corners differ mod 6).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairDelta
namespace LibAccPairDelta6
open LibMod (md)
open LibAccB2Walsh (cntB)
open LibAccXm6W (cntGW)
open LibAccSqAdd (setB noPair sq_add)
open LibAccUncSens (len_setB)
open LibAccE2Polar (e2)

/-- **two_step6.** If the top reads only the number of gates on modulo 6, two inputs whose counts of ones differ by
    exactly 2 have different gate counts modulo 6. -/
theorem two_step6 (n : Nat) (G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW G x)) = e2 x) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n) (h2 : cntB y = cntB x + 2) : md 6 (cntGW G y) ≠ md 6 (cntGW G x) := fun e => by
  have t := LibAccTwoStep.two_step n G (fun c => ψ (md 6 c)) hc x y hx hy h2
  have t2 : ψ (md 6 (cntGW G y)) = !ψ (md 6 (cntGW G x)) := t
  rw [e] at t2
  cases h : ψ (md 6 (cntGW G x)) <;> rw [h] at t2 <;> exact Bool.noConfusion t2

/-- **pair_delta6.** With a top that reads the gate count modulo 6, for a pair i, j read by no common gate the
    corner counts satisfy md 6 (c11 + c00) = md 6 (c10 + c01) while md 6 c11 != md 6 c00. -/
theorem pair_delta6 (n : Nat) (G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW G x)) = e2 x) (i j : Nat) (hij : i ≠ j) (hnp : noPair i j G)
    (x : List Bool) (hx : x.length = n) (hi : i < n) (hj : j < n) :
    cntGW G (setB (setB x i true) j true) + cntGW G (setB (setB x i false) j false) =
      cntGW G (setB (setB x i true) j false) + cntGW G (setB (setB x i false) j true) ∧
    md 6 (cntGW G (setB (setB x i true) j true)) ≠ md 6 (cntGW G (setB (setB x i false) j false)) := by
  have l11 : (setB (setB x i true) j true).length = n := by rw [len_setB, len_setB, hx]
  have l00 : (setB (setB x i false) j false).length = n := by rw [len_setB, len_setB, hx]
  exact ⟨sq_add i j hij x G hnp, two_step6 n G ψ hc _ _ l00 l11
    (LibAccPairDelta.cnt_two x i j hij (by rw [hx]; exact hi) (by rw [hx]; exact hj))⟩

end LibAccPairDelta6

#print axioms LibAccPairDelta6.two_step6
#print axioms LibAccPairDelta6.pair_delta6
