/-
  lib/acc/AccB2PairUp.lean — T46 shared library, P vs NP cell 5' (round 1515). A quadratic upper bound for the wires
  of the second count bit in the depth-2 MOD_6 model whose top reads the number of gates on through a table of
  period 6. One gate per pair of inputs i < j, on when (x_i + x_j + 4) mod 6 is nonzero, that is, unless both
  inputs are 1 (gate_and). The number of gates on plus the number of pairs with both inputs 1 is the number of
  pairs (on_e2), so the parity of the gates on gives the parity of e2 = C(|x|, 2), which is bit 1 of the count
  (hi_e2, with the two-bit counter lo, hi). The top table psiP N k = odd N xor odd k has period 2, hence period 6
  (psiP_per). pair_circ: psiP (npairs x) (onAll x) = hi x for every input list x, with 2 * npairs x wires.
    B, gate, gate_and, cnt, pairOn, onAll, npairs, e2, odd, lo, hi, pairOn_add, on_e2, odd_add, lo_cnt, hi_e2,
    psiP, psiP_per, pair_circ
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccB2PairUp
set_option autoImplicit false

def B (b : Bool) : Nat := cond b 1 0

/-- the pair gate: on when x_i + x_j + 4 is not 0 mod 6 -/
def gate (b c : Bool) : Bool := !(Nat.beq ((B b + B c + 4) % 6) 0)

theorem gate_and (b c : Bool) : gate b c = !(b && c) := by
  cases b <;> cases c <;> rfl

def cnt : List Bool → Nat
  | [] => 0
  | b :: w => B b + cnt w

/-- gates on among the pairs (b, c), c in w -/
def pairOn (b : Bool) : List Bool → Nat
  | [] => 0
  | c :: w => B (gate b c) + pairOn b w

/-- gates on among all pairs i < j -/
def onAll : List Bool → Nat
  | [] => 0
  | b :: w => pairOn b w + onAll w

def npairs : List Bool → Nat
  | [] => 0
  | _ :: w => w.length + npairs w

/-- pairs i < j with both inputs 1 -/
def e2 : List Bool → Nat
  | [] => 0
  | b :: w => cond b (cnt w) 0 + e2 w

def odd : Nat → Bool
  | 0 => false
  | n + 1 => !(odd n)

/-- the two-bit counter of the ones: lo = bit 0, hi = bit 1 -/
def lo : List Bool → Bool
  | [] => false
  | b :: w => cond b (!(lo w)) (lo w)

def hi : List Bool → Bool
  | [] => false
  | b :: w => cond b (xor (hi w) (lo w)) (hi w)

theorem pairOn_add (b : Bool) : ∀ w : List Bool, pairOn b w + cond b (cnt w) 0 = w.length
  | [] => by cases b <;> rfl
  | c :: w => by
    have ih := pairOn_add b w
    cases b
    · show B (gate false c) + pairOn false w + 0 = w.length + 1
      have e : B (gate false c) = 1 := by cases c <;> rfl
      rw [e]
      have ih' : pairOn false w = w.length := ih
      rw [ih', Nat.add_zero, Nat.add_comm]
    · have ih' : pairOn true w + cnt w = w.length := ih
      cases c
      · show 1 + pairOn true w + (0 + cnt w) = w.length + 1
        rw [Nat.zero_add, Nat.add_assoc, ih', Nat.add_comm]
      · show 0 + pairOn true w + (1 + cnt w) = w.length + 1
        rw [Nat.zero_add, ← Nat.add_assoc, Nat.add_right_comm, ih']

theorem on_e2 : ∀ x : List Bool, onAll x + e2 x = npairs x
  | [] => rfl
  | b :: w => by
    show pairOn b w + onAll w + (cond b (cnt w) 0 + e2 w) = w.length + npairs w
    rw [← on_e2 w, ← pairOn_add b w]
    generalize pairOn b w = p; generalize onAll w = o; generalize cond b (cnt w) 0 = c; generalize e2 w = e
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm o c e]

theorem odd_add (a : Nat) : ∀ b : Nat, odd (a + b) = xor (odd a) (odd b)
  | 0 => by show odd a = xor (odd a) false; cases odd a <;> rfl
  | b + 1 => by
    show (!(odd (a + b))) = xor (odd a) (!(odd b))
    rw [odd_add a b]; cases odd a <;> cases odd b <;> rfl

theorem lo_cnt : ∀ x : List Bool, lo x = odd (cnt x)
  | [] => rfl
  | b :: w => by
    cases b
    · show lo w = odd (0 + cnt w); rw [Nat.zero_add]; exact lo_cnt w
    · show (!(lo w)) = odd (1 + cnt w); rw [Nat.add_comm, lo_cnt w]; rfl

theorem hi_e2 : ∀ x : List Bool, hi x = odd (e2 x)
  | [] => rfl
  | b :: w => by
    cases b
    · show hi w = odd (0 + e2 w); rw [Nat.zero_add]; exact hi_e2 w
    · show xor (hi w) (lo w) = odd (cnt w + e2 w)
      rw [odd_add, hi_e2 w, lo_cnt w]; cases odd (cnt w) <;> cases odd (e2 w) <;> rfl

/-- the top table: parity of the number of pairs xor parity of the number of gates on -/
def psiP (N k : Nat) : Bool := xor (odd N) (odd k)

theorem psiP_per (N k : Nat) : psiP N (k + 6) = psiP N k := by
  show xor (odd N) (!(!(!(!(!(!(odd k))))))) = xor (odd N) (odd k)
  cases odd k <;> rfl

/-- the pair circuit computes bit 1 of the count of ones -/
theorem pair_circ (x : List Bool) : psiP (npairs x) (onAll x) = hi x := by
  show xor (odd (npairs x)) (odd (onAll x)) = hi x
  rw [← on_e2 x, odd_add, hi_e2 x]
  cases odd (onAll x) <;> cases odd (e2 x) <;> rfl

end LibAccB2PairUp
#print axioms LibAccB2PairUp.gate_and
#print axioms LibAccB2PairUp.pairOn_add
#print axioms LibAccB2PairUp.on_e2
#print axioms LibAccB2PairUp.odd_add
#print axioms LibAccB2PairUp.lo_cnt
#print axioms LibAccB2PairUp.hi_e2
#print axioms LibAccB2PairUp.psiP_per
#print axioms LibAccB2PairUp.pair_circ
