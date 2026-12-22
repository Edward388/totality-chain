/-
  lib/acc/AccFieldCost17.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F17: one call of the SYM
  function FF of AccSymClosedMD. Once the build has fixed the modulus list Ms = msOf … (one entry per layer of the gate
  list, len_msOf), the number S = lenS PF and the output flag, a call at c evaluates
      xb (majZ S (nest Ms c)) flag
  with one bmod per entry of Ms (nestC), one comparison (majZ) and one flip (xb):
      callCost Ms = |Ms| + 2 = |Gl| + 2                                                         (call_le)
  so the per-call cost cc of sat_save is the number of layers plus 2 (unit-cost arithmetic as in the table phase).
    nestC, nestC_val, nestC_cnt, len_msOf, callCost, call_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost16

namespace LibAccFieldCost17
open LibAccDepthSeed LibAccSumFold LibAccTopMajC LibAccBMod

/-- the counted nest: value and number of bmod steps. -/
def nestC : List Nat → Int → Int × Nat
  | [], y => (y, 0)
  | M :: Ms, y => (bmod M (nestC Ms y).1, (nestC Ms y).2 + 1)

theorem nestC_val : ∀ (Ms : List Nat) (y : Int), (nestC Ms y).1 = nest Ms y
  | [], _ => rfl
  | M :: Ms, y => by
    show bmod M (nestC Ms y).1 = bmod M (nest Ms y)
    rw [nestC_val Ms y]

theorem nestC_cnt : ∀ (Ms : List Nat) (y : Int), (nestC Ms y).2 = Ms.length
  | [], _ => rfl
  | _ :: Ms, y => congrArg (· + 1) (nestC_cnt Ms y)

theorem len_msOf : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat), (msOf Gl Bd D N).length = Gl.length
  | [], _, _, _ => rfl
  | (_, _, _, _) :: Gl, _, _, _ => congrArg (· + 1) (len_msOf Gl _ _ _)

/-- one call: the nest, one comparison, one flip. -/
def callCost (Ms : List Nat) (y : Int) : Nat := (nestC Ms y).2 + 2

/-- **The per-call cost.** -/
theorem call_le (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat) (y : Int) :
    callCost (msOf Gl Bd D N) y = Gl.length + 2 := by
  unfold callCost
  rw [nestC_cnt, len_msOf]

end LibAccFieldCost17

#print axioms LibAccFieldCost17.nestC_val
#print axioms LibAccFieldCost17.nestC_cnt
#print axioms LibAccFieldCost17.len_msOf
#print axioms LibAccFieldCost17.call_le
