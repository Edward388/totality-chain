/-
  lib/acc/AccB2Top2Up9.lean — T46 shared library, P vs NP cell 5' (round 725). **A 26-wire MOD_2-top circuit for
  bit 1 of the count of 9 bits.** With gate sets A = {0..4}, B = {0,1,2,5,6}, C = {3..7}, D = {0,1,2,7,8},
  E = {3,4,8}, F = {5,6,8} (5 + 5 + 5 + 5 + 3 + 3 = 26 wires) and c_S = |x and S| mod 6:
  bit1 |x| = [c_A in {2,3}] xor [c_B in {2,3}] xor [c_C in {2,3}] xor [c_D in {2,3}] xor [c_E in {0,1}] xor [c_F in {0,1}]
  for every x < 2^9 (b2_top2_9). Upper bound for n = 9; the search with gates of fan-in at most 5
  (work/certs/b2m3/b2top2s_max.py) finds nothing with 25 or fewer wires.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Top2Up7
namespace LibAccB2Top2Up9
set_option autoImplicit false
open LibAccB2Top2Up7 (bitc bitcS b1 g23 g01 eqB eqB_eq and_l and_r)

def cntS (S x : Nat) : Nat := bitcS 9 x S

/-- The circuit: a MOD_2 top over six MOD_6 gates (26 wires). -/
def circ (x : Nat) : Bool :=
  xor (g23 (cntS 31 x)) (xor (g23 (cntS 103 x)) (xor (g23 (cntS 248 x)) (xor (g23 (cntS 391 x))
    (xor (g01 (cntS 280 x)) (g01 (cntS 352 x))))))

def allOk : Nat → Bool
  | 0 => true
  | k + 1 => eqB (circ k) (b1 (bitc 9 k)) && allOk k

set_option maxRecDepth 80000 in
theorem allOk_512 : allOk 512 = true := rfl

theorem allOk_spec : ∀ k, allOk k = true → ∀ x, x < k → circ x = b1 (bitc 9 x)
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    cases Nat.lt_or_ge x k with
    | inl hl => exact allOk_spec k (and_r h) x hl
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
      rw [e]; exact eqB_eq _ _ (and_l h)

/-- **26 wires suffice for n = 9.** -/
theorem b2_top2_9 (x : Nat) (hx : x < 512) : circ x = b1 (bitc 9 x) := allOk_spec 512 allOk_512 x hx

end LibAccB2Top2Up9

#print axioms LibAccB2Top2Up9.cntS
#print axioms LibAccB2Top2Up9.circ
#print axioms LibAccB2Top2Up9.allOk
#print axioms LibAccB2Top2Up9.allOk_512
#print axioms LibAccB2Top2Up9.allOk_spec
#print axioms LibAccB2Top2Up9.b2_top2_9
