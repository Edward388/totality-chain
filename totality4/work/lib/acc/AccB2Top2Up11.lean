/-
  lib/acc/AccB2Top2Up11.lean — T46 shared library, P vs NP cell 5' (round 727). **A 33-wire MOD_2-top circuit for
  bit 1 of the count of 11 bits.** Seven MOD_6 gates, all with gate function [c in {2,3}] (bit 1 of the count, exact
  since every set has at most 5 elements), on the sets (bit masks) 304, 327, 174, 1558, 1633, 217, 1928
  (3 + 5 * 6 = 33 wires): their xor equals bit 1 of the count for every x < 2^11 (b2_top2_11). Every pair of the 11
  positions lies in an odd number of these sets (an odd clique cover of K_11). Found by work/certs/b2m3/b2anneal.py
  seeded with the n = 10 circuit of AccB2Top2Up10; gate functions re-solved by work/certs/b2m3/ver11.py.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Top2Up7
namespace LibAccB2Top2Up11
set_option autoImplicit false
open LibAccB2Top2Up7 (bitc bitcS b1 g23 eqB eqB_eq and_l and_r)

def cntS (S x : Nat) : Nat := bitcS 11 x S

/-- The circuit: a MOD_2 top over seven MOD_6 gates (33 wires). -/
def circ (x : Nat) : Bool :=
  xor (g23 (cntS 304 x)) (xor (g23 (cntS 327 x)) (xor (g23 (cntS 174 x)) (xor (g23 (cntS 1558 x))
    (xor (g23 (cntS 1633 x)) (xor (g23 (cntS 217 x)) (g23 (cntS 1928 x)))))))

def allOk : Nat → Bool
  | 0 => true
  | k + 1 => eqB (circ k) (b1 (bitc 11 k)) && allOk k

set_option maxRecDepth 320000 in
theorem allOk_2048 : allOk 2048 = true := rfl

theorem allOk_spec : ∀ k, allOk k = true → ∀ x, x < k → circ x = b1 (bitc 11 x)
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    cases Nat.lt_or_ge x k with
    | inl hl => exact allOk_spec k (and_r h) x hl
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
      rw [e]; exact eqB_eq _ _ (and_l h)

/-- **33 wires suffice for n = 11.** -/
theorem b2_top2_11 (x : Nat) (hx : x < 2048) : circ x = b1 (bitc 11 x) := allOk_spec 2048 allOk_2048 x hx

end LibAccB2Top2Up11

#print axioms LibAccB2Top2Up11.cntS
#print axioms LibAccB2Top2Up11.circ
#print axioms LibAccB2Top2Up11.allOk
#print axioms LibAccB2Top2Up11.allOk_2048
#print axioms LibAccB2Top2Up11.allOk_spec
#print axioms LibAccB2Top2Up11.b2_top2_11
