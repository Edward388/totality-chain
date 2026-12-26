/-
  lib/acc/AccB2Top2Up7.lean — T46 shared library, P vs NP cell 5' (round 716). **An 18-wire MOD_2-top circuit for
  bit 1 of the count of 7 bits.** With gate sets A = {0..4}, B = {0,1,2,3,5}, C = {0,1,2,3,6}, D = {4,5,6}
  (5 + 5 + 5 + 3 = 18 wires) and c_S = |x and S| mod 6:
  bit1 |x| = 1 xor [c_A in {2,3}] xor [c_B in {2,3}] xor [c_C in {2,3}] xor [c_D in {0,1}] for every x < 2^7
  (b2_top2_7). This certifies the search value 18 of work/certs/b2m3/b2top2c.py from above (the search shows no
  circuit of this shape with fewer wires).
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccB2Top2Up7
set_option autoImplicit false

/-- Number of ones among the low k bits of x. -/
def bitc : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => x % 2 + bitc k (x / 2)

/-- Number of positions among the low k bits where both x and S have a one. -/
def bitcS : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, S => (x % 2) * (S % 2) + bitcS k (x / 2) (S / 2)

def cntS (S x : Nat) : Nat := bitcS 7 x S

def b1 (c : Nat) : Bool := Nat.beq ((c / 2) % 2) 1

def g23 (c : Nat) : Bool := Nat.beq (c % 6) 2 || Nat.beq (c % 6) 3

def g01 (c : Nat) : Bool := Nat.beq (c % 6) 0 || Nat.beq (c % 6) 1

/-- The circuit: a MOD_2 top over four MOD_6 gates (18 wires). -/
def circ (x : Nat) : Bool :=
  xor true (xor (g23 (cntS 31 x)) (xor (g23 (cntS 47 x)) (xor (g23 (cntS 79 x)) (g01 (cntS 112 x)))))

def eqB (a b : Bool) : Bool := match a, b with
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem eqB_eq : ∀ a b : Bool, eqB a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

def allOk : Nat → Bool
  | 0 => true
  | k + 1 => eqB (circ k) (b1 (bitc 7 k)) && allOk k

set_option maxRecDepth 20000 in
theorem allOk_128 : allOk 128 = true := rfl

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem allOk_spec : ∀ k, allOk k = true → ∀ x, x < k → circ x = b1 (bitc 7 x)
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    cases Nat.lt_or_ge x k with
    | inl hl => exact allOk_spec k (and_r h) x hl
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
      rw [e]; exact eqB_eq _ _ (and_l h)

/-- **18 wires suffice for n = 7.** -/
theorem b2_top2_7 (x : Nat) (hx : x < 128) : circ x = b1 (bitc 7 x) := allOk_spec 128 allOk_128 x hx

end LibAccB2Top2Up7

#print axioms LibAccB2Top2Up7.bitc
#print axioms LibAccB2Top2Up7.bitcS
#print axioms LibAccB2Top2Up7.cntS
#print axioms LibAccB2Top2Up7.b1
#print axioms LibAccB2Top2Up7.g23
#print axioms LibAccB2Top2Up7.g01
#print axioms LibAccB2Top2Up7.circ
#print axioms LibAccB2Top2Up7.eqB
#print axioms LibAccB2Top2Up7.eqB_eq
#print axioms LibAccB2Top2Up7.allOk
#print axioms LibAccB2Top2Up7.allOk_128
#print axioms LibAccB2Top2Up7.and_l
#print axioms LibAccB2Top2Up7.and_r
#print axioms LibAccB2Top2Up7.allOk_spec
#print axioms LibAccB2Top2Up7.b2_top2_7
