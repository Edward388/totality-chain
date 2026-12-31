/-
  lib/acc/AccPairDelta.lean — T46 shared library, P vs NP cell 5' (round 1215, two_step on uncovered pairs).
  pair_delta: in a depth-2 MOD_6 circuit (any top) computing the second count bit, if no gate reads both i and j
  (noPair), then for every x the single changes at i and at j do not cancel: c(x+i) + c(x+j) != 2 c(x) for the number
  c of gates on (sq_add + two_step_ne). cnt_two, add_rc.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTwoStep
import lib.acc.AccUncSens
namespace LibAccPairDelta
open LibAccB2Walsh (cntB)
open LibAccXm6W (cntGW)
open LibAccSqAdd (setB noPair sq_add setB_comm)
open LibAccUncSens (len_setB cnt_set)
open LibAccE2Polar (e2)

theorem add_rc (a c : Nat) : ∀ b : Nat, a + b = c + b → a = c
  | 0, h => h
  | b + 1, h => add_rc a c b (Nat.succ.inj h)

theorem cnt_two (x : List Bool) (i j : Nat) (hij : i ≠ j) (hi : i < x.length) (hj : j < x.length) :
    cntB (setB (setB x i true) j true) = cntB (setB (setB x i false) j false) + 2 := by
  have a1 := cnt_set (setB x i true) j (by rw [len_setB]; exact hj)
  rw [a1, setB_comm x i j true false hij]
  have a2 := cnt_set (setB x j false) i (by rw [len_setB]; exact hi)
  rw [a2, ← setB_comm x i j false false hij]

/-- **pair_delta.** In a depth-2 MOD_6 circuit (any top) computing the second count bit, if no gate reads both
    i and j, then for every x the two single changes do not cancel: c(x+i) + c(x+j) != 2 c(x), where c is the
    number of gates on and x+i sets position i to one. -/
theorem pair_delta (n : Nat) (G : List (List Nat × Nat)) (φ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → φ (cntGW G x) = e2 x) (i j : Nat) (hij : i ≠ j) (hnp : noPair i j G)
    (x : List Bool) (hx : x.length = n) (hi : i < n) (hj : j < n) :
    cntGW G (setB (setB x i true) j false) + cntGW G (setB (setB x i false) j true) ≠
      cntGW G (setB (setB x i false) j false) + cntGW G (setB (setB x i false) j false) := fun e => by
  have l11 : (setB (setB x i true) j true).length = n := by rw [len_setB, len_setB, hx]
  have l00 : (setB (setB x i false) j false).length = n := by rw [len_setB, len_setB, hx]
  have ne := LibAccTwoStep.two_step_ne n G φ hc _ _ l00 l11
    (cnt_two x i j hij (by rw [hx]; exact hi) (by rw [hx]; exact hj))
  have sq := sq_add i j hij x G hnp
  rw [e] at sq
  exact ne (add_rc _ _ _ sq)

end LibAccPairDelta

#print axioms LibAccPairDelta.pair_delta
#print axioms LibAccPairDelta.cnt_two
#print axioms LibAccPairDelta.add_rc
