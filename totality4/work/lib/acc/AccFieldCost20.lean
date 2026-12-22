/-
  lib/acc/AccFieldCost20.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F20: the gate list glOf
  of the build. One layer layerOf S l is one pass over the slots, each slot costing one comparison, one gate and one
  list step (gateAt shares the slot's gate, so no wires are copied): layC S = 3·|S| (layC_eq). The layer's prime index
  kAt is one remainder, one comparison and a walk of at most R list steps (charged R + 4). So
      glCost S R L = L·(3·|S| + R + 6)                                                         (glCost_eq)
  for the L layers of glOf S R ps kd n t L.
    layC, layC_eq, glCost, glCost_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost19

namespace LibAccFieldCost20
open LibAccTimedSlots

/-- the counted pass of one layer. -/
def layC : List Slot → Nat
  | [] => 0
  | _ :: S => 3 + layC S

theorem layC_eq : ∀ S : List Slot, layC S = 3 * S.length
  | [] => rfl
  | _ :: S => by
    show 3 + layC S = 3 * (S.length + 1)
    rw [layC_eq S]
    generalize S.length = a; lib_nat

/-- the counted gate list: per layer one pass, the prime index (R + 4) and one list step (2). -/
def glCost (S : List Slot) (R : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => layC S + (R + 4) + 2 + glCost S R L

/-- **The gate list in the build.** -/
theorem glCost_eq (S : List Slot) (R : Nat) : ∀ L, glCost S R L = L * (3 * S.length + R + 6)
  | 0 => (Nat.zero_mul _).symm
  | L + 1 => by
    show layC S + (R + 4) + 2 + glCost S R L = (L + 1) * (3 * S.length + R + 6)
    rw [layC_eq, glCost_eq S R L]
    generalize S.length = a; lib_nat

end LibAccFieldCost20

#print axioms LibAccFieldCost20.layC_eq
#print axioms LibAccFieldCost20.glCost_eq
