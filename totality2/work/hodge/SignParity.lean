/-
  hodge/SignParity.lean — T41 (goal G529b-q, piece 3): a sum of an odd number of signs ±1 is never zero. Signs are
  a list of Booleans (true = +1, false = −1) and the sum vanishes iff the two counts agree:
    pos_add_neg  #(+1) + #(−1) = length,
    sign_ne      length = 2k + 1 ⇒ #(+1) ≠ #(−1).
  For the quadratic character mod p ≡ 3 (mod 4), H = Σ_{a<p/2} (a/p) has (p − 1)/2 (odd) terms, so H ≠ 0.

  Lean 4 core plus bsd/TorsionImage (odd_ne_even).
-/
import bsd.TorsionImage

namespace SignParity

def pos : List Bool → Nat
  | [] => 0
  | true :: l => pos l + 1
  | false :: l => pos l

def neg : List Bool → Nat
  | [] => 0
  | true :: l => neg l
  | false :: l => neg l + 1

theorem pos_add_neg : ∀ l : List Bool, pos l + neg l = l.length
  | [] => rfl
  | true :: l => by
    show pos l + 1 + neg l = l.length + 1
    rw [Nat.add_right_comm, pos_add_neg l]
  | false :: l => by
    show pos l + (neg l + 1) = l.length + 1
    rw [← Nat.add_assoc, pos_add_neg l]

theorem two_mul' : ∀ c : Nat, c + c = 2 * c
  | 0 => rfl
  | c + 1 => by
    show c + 1 + c + 1 = 2 * c + 1 + 1
    rw [← two_mul' c, Nat.add_right_comm c 1 c]

/-- **an odd number of signs ±1 does not sum to zero** -/
theorem sign_ne (l : List Bool) (k : Nat) (hl : l.length = 2 * k + 1) : pos l ≠ neg l := by
  intro h
  have e := pos_add_neg l
  rw [h, hl, two_mul'] at e
  exact TorsionImage.odd_ne_even k (neg l) e.symm

end SignParity

#print axioms SignParity.pos_add_neg
#print axioms SignParity.two_mul'
#print axioms SignParity.sign_ne
