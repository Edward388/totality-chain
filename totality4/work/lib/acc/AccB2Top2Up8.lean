/-
  lib/acc/AccB2Top2Up8.lean — T46 shared library, P vs NP cell 5' (round 724). **A 23-wire MOD_2-top circuit for
  bit 1 of the count of 8 bits.** With gate sets A = {0..4}, B = {0,1,2,5,6}, C = {3..7}, D = {0,1,2,7}, E = {3,4},
  F = {5,6} (5 + 5 + 5 + 4 + 2 + 2 = 23 wires) and c_S = |x and S| mod 6:
  bit1 |x| = [c_A in {0,3,4}] xor [c_B in {0,3,4}] xor [c_C in {2,3}] xor [c_D in {2,3}] xor [c_E = 0] xor [c_F = 0]
  for every x < 2^8 (b2_top2_8). The symmetry-broken search work/certs/b2m3/b2top2s.py shows no circuit of this
  shape with 22 or fewer wires, so 23 is the n = 8 minimum; every gate has at most 5 inputs.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Top2Up7
namespace LibAccB2Top2Up8
set_option autoImplicit false
open LibAccB2Top2Up7 (bitc bitcS b1 g23 eqB eqB_eq and_l and_r)

def cntS (S x : Nat) : Nat := bitcS 8 x S

def g034 (c : Nat) : Bool := Nat.beq (c % 6) 0 || Nat.beq (c % 6) 3 || Nat.beq (c % 6) 4

def g0 (c : Nat) : Bool := Nat.beq (c % 6) 0

/-- The circuit: a MOD_2 top over six MOD_6 gates (23 wires). -/
def circ (x : Nat) : Bool :=
  xor (g034 (cntS 31 x)) (xor (g034 (cntS 103 x)) (xor (g23 (cntS 248 x)) (xor (g23 (cntS 135 x))
    (xor (g0 (cntS 24 x)) (g0 (cntS 96 x))))))

def allOk : Nat → Bool
  | 0 => true
  | k + 1 => eqB (circ k) (b1 (bitc 8 k)) && allOk k

set_option maxRecDepth 40000 in
theorem allOk_256 : allOk 256 = true := rfl

theorem allOk_spec : ∀ k, allOk k = true → ∀ x, x < k → circ x = b1 (bitc 8 x)
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    cases Nat.lt_or_ge x k with
    | inl hl => exact allOk_spec k (and_r h) x hl
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
      rw [e]; exact eqB_eq _ _ (and_l h)

/-- **23 wires suffice for n = 8.** -/
theorem b2_top2_8 (x : Nat) (hx : x < 256) : circ x = b1 (bitc 8 x) := allOk_spec 256 allOk_256 x hx

end LibAccB2Top2Up8

#print axioms LibAccB2Top2Up8.cntS
#print axioms LibAccB2Top2Up8.g034
#print axioms LibAccB2Top2Up8.g0
#print axioms LibAccB2Top2Up8.circ
#print axioms LibAccB2Top2Up8.allOk
#print axioms LibAccB2Top2Up8.allOk_256
#print axioms LibAccB2Top2Up8.allOk_spec
#print axioms LibAccB2Top2Up8.b2_top2_8
