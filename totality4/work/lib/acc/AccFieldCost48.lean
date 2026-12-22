/-
  lib/acc/AccFieldCost48.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F48: the two other
  parts of the counted table list (AccFieldCost46). The pruning cells of a list whose rows have length at most r:
      cellsP L ≤ |L|·(r + 1)                                                                     (cellsP_le)
  and the OR-rest build count has an explicit bit bound:
      2^k·Z + 1 ≤ 2^(k + depth Z + 1)                                                            (orRest_bits)
  with a bit form of the first, cellsP_bits.
    cellsP_le, cellsP_bits, orRest_bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost47

namespace LibAccFieldCost48
open LibAccSatCostB23 LibAccFieldCost42 LibAccFieldCost44 LibAccAmpDepth LibAccFieldCost23

/-- every row has length at most r. -/
def RowsLe (r : Nat) : List (List Nat) → Prop
  | [] => True
  | ms :: L => ms.length ≤ r ∧ RowsLe r L

theorem cellsP_le (r : Nat) : ∀ (L : List (List Nat)), RowsLe r L → cellsP L ≤ L.length * (r + 1)
  | [], _ => Nat.zero_le _
  | ms :: L, ⟨h1, h2⟩ => by
    show cellsP L + ms.length + 1 ≤ (L.length + 1) * (r + 1)
    have e : (L.length + 1) * (r + 1) = L.length * (r + 1) + r + 1 := by generalize L.length = z; lib_nat
    rw [e]
    exact Nat.add_le_add_right (Nat.add_le_add (cellsP_le r L h2) h1) 1

theorem cellsP_bits (r a b : Nat) (L : List (List Nat)) (hR : RowsLe r L) (hl : L.length ≤ 2 ^ a)
    (hr : r + 1 ≤ 2 ^ b) : cellsP L ≤ 2 ^ (a + b) :=
  Nat.le_trans (cellsP_le r L hR) (b_mul hl hr)

theorem orRest_bits (k Z : Nat) : 2 ^ k * Z + 1 ≤ 2 ^ (k + depth Z + 1) := by
  have h1 : 2 ^ k * Z ≤ 2 ^ (k + depth Z) := b_mul (Nat.le_refl _) (b_depth Z)
  have h2 : 1 ≤ 2 ^ (k + depth Z) := pow2_mono (Nat.zero_le _)
  exact b_add h1 h2

end LibAccFieldCost48

#print axioms LibAccFieldCost48.cellsP_le
#print axioms LibAccFieldCost48.cellsP_bits
#print axioms LibAccFieldCost48.orRest_bits
