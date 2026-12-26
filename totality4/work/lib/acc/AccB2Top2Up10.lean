/-
  lib/acc/AccB2Top2Up10.lean — T46 shared library, P vs NP cell 5' (round 726). **A 30-wire MOD_2-top circuit for
  bit 1 of the count of 10 bits.** Seven MOD_6 gates of fan-in 3..5 on the sets (as bit masks) 534, 304, 609, 327,
  174, 217, 904 (4 + 3 + 4 + 5 + 5 + 5 + 4 = 30 wires), with gate functions [c in {0,3,4}], [c in {1,2}],
  [c in {2,3}], [c in {2,3}], [c in {0,3,4}], [c in {2,3}], [c in {1,2}] of c = |x and S| mod 6, combined by xor,
  equal bit 1 of the count for every x < 2^10 (b2_top2_10). Found by work/certs/b2m3/b2anneal.py, gate functions
  re-solved by work/certs/b2m3/ver10.py.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Top2Up8
namespace LibAccB2Top2Up10
set_option autoImplicit false
open LibAccB2Top2Up7 (bitc bitcS b1 g23 eqB eqB_eq and_l and_r)
open LibAccB2Top2Up8 (g034)

def cntS (S x : Nat) : Nat := bitcS 10 x S

def g12 (c : Nat) : Bool := Nat.beq (c % 6) 1 || Nat.beq (c % 6) 2

/-- The circuit: a MOD_2 top over seven MOD_6 gates (30 wires). -/
def circ (x : Nat) : Bool :=
  xor (g034 (cntS 534 x)) (xor (g12 (cntS 304 x)) (xor (g23 (cntS 609 x)) (xor (g23 (cntS 327 x))
    (xor (g034 (cntS 174 x)) (xor (g23 (cntS 217 x)) (g12 (cntS 904 x)))))))

def allOk : Nat → Bool
  | 0 => true
  | k + 1 => eqB (circ k) (b1 (bitc 10 k)) && allOk k

set_option maxRecDepth 160000 in
theorem allOk_1024 : allOk 1024 = true := rfl

theorem allOk_spec : ∀ k, allOk k = true → ∀ x, x < k → circ x = b1 (bitc 10 x)
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    cases Nat.lt_or_ge x k with
    | inl hl => exact allOk_spec k (and_r h) x hl
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
      rw [e]; exact eqB_eq _ _ (and_l h)

/-- **30 wires suffice for n = 10.** -/
theorem b2_top2_10 (x : Nat) (hx : x < 1024) : circ x = b1 (bitc 10 x) := allOk_spec 1024 allOk_1024 x hx

end LibAccB2Top2Up10

#print axioms LibAccB2Top2Up10.cntS
#print axioms LibAccB2Top2Up10.g12
#print axioms LibAccB2Top2Up10.circ
#print axioms LibAccB2Top2Up10.allOk
#print axioms LibAccB2Top2Up10.allOk_1024
#print axioms LibAccB2Top2Up10.allOk_spec
#print axioms LibAccB2Top2Up10.b2_top2_10
