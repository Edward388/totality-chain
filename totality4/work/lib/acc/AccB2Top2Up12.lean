/-
  lib/acc/AccB2Top2Up12.lean — T46 shared library, P vs NP cell 5' (round 731). **A 48-wire MOD_2-top circuit for bit 1
  of the count of 12 bits from the projective plane of order 3.** The 13 lines {i, i+1, i+3, i+9} mod 13 of PG(2,3)
  cover every pair of the 13 points exactly once (point 12 is dropped: the 4 lines through it become 3-sets, 48 wires). Each line is one MOD_6 gate computing
  bit 1 of its own count ([c in {2,3}], exact since a line has at most 4 points); the xor of the gates equals bit 1 of
  the count for every x < 2^12 (b2_top2_12). Gate sets as bit masks: 523, 1046, 2092, 88, 177, 354, 708, 1416, 2832, 1568, 3137, 2178, 261.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Top2Up7
namespace LibAccB2Top2Up12
set_option autoImplicit false
open LibAccB2Top2Up7 (bitc bitcS b1 g23 eqB eqB_eq and_l and_r)

def masks : List Nat := [523, 1046, 2092, 88, 177, 354, 708, 1416, 2832, 1568, 3137, 2178, 261]

/-- xor over the gate sets of bit 1 of the count on that set. -/
def gx (x : Nat) : List Nat → Bool
  | [] => false
  | S :: R => xor (g23 (bitcS 12 x S)) (gx x R)

def circ (x : Nat) : Bool := gx x masks

def allOk : Nat → Bool
  | 0 => true
  | k + 1 => eqB (circ k) (b1 (bitc 12 k)) && allOk k

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem allOk_4096 : allOk 4096 = true := rfl

theorem allOk_spec : ∀ k, allOk k = true → ∀ x, x < k → circ x = b1 (bitc 12 x)
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    cases Nat.lt_or_ge x k with
    | inl hl => exact allOk_spec k (and_r h) x hl
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
      rw [e]; exact eqB_eq _ _ (and_l h)

/-- **48 wires suffice for n = 12.** -/
theorem b2_top2_12 (x : Nat) (hx : x < 4096) : circ x = b1 (bitc 12 x) := allOk_spec 4096 allOk_4096 x hx

end LibAccB2Top2Up12

#print axioms LibAccB2Top2Up12.masks
#print axioms LibAccB2Top2Up12.gx
#print axioms LibAccB2Top2Up12.circ
#print axioms LibAccB2Top2Up12.allOk
#print axioms LibAccB2Top2Up12.allOk_4096
#print axioms LibAccB2Top2Up12.allOk_spec
#print axioms LibAccB2Top2Up12.b2_top2_12
