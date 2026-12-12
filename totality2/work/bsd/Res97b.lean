/-
  bsd/Res97b.lean — T39 (goal G289e-5, piece e): the residue tables of bsd/Res97 in a form that can be used in
  proofs without the core List lemmas (which bring propext): bounded quantifiers by structural recursion,
    allBelow n f   (∀ x < n, f x),      anyBelow n f   (∃ x < n, f x),
    all_below      allBelow n f = true, x < n ⇒ f x = true,
    any_below      x < n, f x = true ⇒ anyBelow n f = true,
  and the tables
    t5a   ∀ x z < 97, (x, z) ≠ (0, 0), G2(x, z) ≡ 0 ⇒ −6·G1(x, z) is not a square mod 97,
    t5b   ∀ x z < 97, (x, z) ≠ (0, 0), G1(x, z) ≡ 0 ⇒ G2(x, z) is not a square mod 97,
    t7a, t7b   the same for C7 mod 73,
  by rfl (values by core %, fast in the kernel; ModLink relates % to lib/ModN).
  Lean 4 core.
-/
set_option maxRecDepth 100000

namespace Res97b

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => f n || anyBelow f n

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl
theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem all_below (f : Nat → Bool) : ∀ n x, allBelow f n = true → x < n → f x = true
  | 0, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, h, hx => by
    cases Nat.lt_or_ge x n with
    | inl hlt => exact all_below f n x (and_right h) hlt
    | inr hge =>
      have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ hx) hge
      rw [e]; exact and_left h

theorem any_below (f : Nat → Bool) : ∀ n x, x < n → f x = true → anyBelow f n = true
  | 0, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, hx, hf => by
    show (f n || anyBelow f n) = true
    cases Nat.lt_or_ge x n with
    | inl hlt => rw [any_below f n x hlt hf]; cases f n <;> rfl
    | inr hge =>
      have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ hx) hge
      rw [← e, hf]; rfl

def isSq (p m : Nat) : Bool := anyBelow (fun s => Nat.beq (s * s % p) m) p

def g2_97 (x z : Nat) : Nat := (4 * x * x + 3 * x * z + 93 * z * z) % 97
def g1_97 (x z : Nat) : Nat := (3 * x * x + 81 * x * z + 94 * z * z) % 97
def m6g1_97 (x z : Nat) : Nat := (79 * x * x + 96 * x * z + 18 * z * z) % 97
def h2_73 (x z : Nat) : Nat := (9 * x * x + 65 * x * z + 64 * z * z) % 73
def h1_73 (x z : Nat) : Nat := (2 * x * x + 9 * x * z + 71 * z * z) % 73
def s6h1_73 (x z : Nat) : Nat := (12 * x * x + 54 * x * z + 61 * z * z) % 73

def t5a : Bool := allBelow (fun x => allBelow (fun z =>
  Nat.beq (x + z) 0 || !(Nat.beq (g2_97 x z) 0) || !(isSq 97 (m6g1_97 x z))) 97) 97
def t5b : Bool := allBelow (fun x => allBelow (fun z =>
  Nat.beq (x + z) 0 || !(Nat.beq (g1_97 x z) 0) || !(isSq 97 (g2_97 x z))) 97) 97
def t7a : Bool := allBelow (fun x => allBelow (fun z =>
  Nat.beq (x + z) 0 || !(Nat.beq (h2_73 x z) 0) || !(isSq 73 (s6h1_73 x z))) 73) 73
def t7b : Bool := allBelow (fun x => allBelow (fun z =>
  Nat.beq (x + z) 0 || !(Nat.beq (h1_73 x z) 0) || !(isSq 73 (h2_73 x z))) 73) 73

theorem t5a_ok : t5a = true := rfl
theorem t5b_ok : t5b = true := rfl
theorem t7a_ok : t7a = true := rfl
theorem t7b_ok : t7b = true := rfl

end Res97b

#print axioms Res97b.and_left
#print axioms Res97b.and_right
#print axioms Res97b.all_below
#print axioms Res97b.any_below
#print axioms Res97b.t5a_ok
#print axioms Res97b.t5b_ok
#print axioms Res97b.t7a_ok
#print axioms Res97b.t7b_ok
