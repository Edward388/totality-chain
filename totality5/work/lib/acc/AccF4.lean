/-
  lib/acc/AccF4.lean — T46 shared library, P vs NP cell 5' (round 922, MOD_2 o MOD_3 AND bound, part 1). **The field
  F_4 and Fourier analysis on Z_3 over it.** F4 (0, 1, w, w2 with w^2 = w + 1), add, mul, pw (w^j); a function on Z_3
  is a triple V3; four u j = sum_s u(s) w^(j s). stepV c a u (s) = c u(s) + u(s + a). four_step: the Fourier
  coefficient of stepV (w^J) a u at j is (w^J + w^(2 j a)) times that of u. four_inj: a triple with all Fourier
  coefficients 0 is 0. Lean 4 core only, proofs by decide on finite types, no axioms.
-/
namespace LibAccF4
set_option autoImplicit false

inductive F4 where
  | z | o | w | w2

def add : F4 → F4 → F4
  | .z, x => x
  | .o, .z => .o
  | .o, .o => .z
  | .o, .w => .w2
  | .o, .w2 => .w
  | .w, .z => .w
  | .w, .o => .w2
  | .w, .w => .z
  | .w, .w2 => .o
  | .w2, .z => .w2
  | .w2, .o => .w
  | .w2, .w => .o
  | .w2, .w2 => .z

def mul : F4 → F4 → F4
  | .z, _ => .z
  | .o, x => x
  | .w, .z => .z
  | .w, .o => .w
  | .w, .w => .w2
  | .w, .w2 => .o
  | .w2, .z => .z
  | .w2, .o => .w2
  | .w2, .w => .o
  | .w2, .w2 => .w

def beqF : F4 → F4 → Bool
  | .z, .z => true
  | .o, .o => true
  | .w, .w => true
  | .w2, .w2 => true
  | .z, .o => false
  | .z, .w => false
  | .z, .w2 => false
  | .o, .z => false
  | .o, .w => false
  | .o, .w2 => false
  | .w, .z => false
  | .w, .o => false
  | .w, .w2 => false
  | .w2, .z => false
  | .w2, .o => false
  | .w2, .w => false

theorem beqF_eq : ∀ x y : F4, beqF x y = true → x = y
  | .z, .z, _ => rfl
  | .o, .o, _ => rfl
  | .w, .w, _ => rfl
  | .w2, .w2, _ => rfl

instance : DecidableEq F4 := fun x y =>
  match h : beqF x y with
  | true => isTrue (beqF_eq x y h)
  | false => isFalse (fun e => by subst e; cases x <;> exact Bool.noConfusion h)

/-- w^j for j < 3 (j mod 3 in general). -/
def pw : Nat → F4
  | 0 => .o
  | 1 => .w
  | 2 => .w2
  | j + 3 => pw j

structure V3 where
  a0 : F4
  a1 : F4
  a2 : F4

def V3.get (u : V3) : Nat → F4
  | 0 => u.a0
  | 1 => u.a1
  | 2 => u.a2
  | s + 3 => u.get s

def four (u : V3) (j : Nat) : F4 :=
  add (add (u.get 0) (mul (u.get 1) (pw j))) (mul (u.get 2) (pw (2 * j)))

def stepV (c : F4) (a : Nat) (u : V3) : V3 :=
  ⟨add (mul c (u.get 0)) (u.get a), add (mul c (u.get 1)) (u.get (1 + a)), add (mul c (u.get 2)) (u.get (2 + a))⟩


/-- **four_step.** -/
theorem four_step : ∀ (J a j : Nat), J < 3 → a < 3 → j < 3 → ∀ u : V3,
    four (stepV (pw J) a u) j = mul (add (pw J) (pw (2 * j * a))) (four u j)
  | 0, 0, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 0, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 0, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 0, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 0, 1, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 1, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 1, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 1, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 0, 2, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 2, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 2, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 2, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 0, a + 3, _, _, h, _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 a))
  | 1, 0, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 0, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 0, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 0, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 1, 1, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 1, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 1, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 1, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 1, 2, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 2, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 2, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 2, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 1, a + 3, _, _, h, _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 a))
  | 2, 0, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 0, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 0, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 0, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 2, 1, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 1, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 1, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 1, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 2, 2, 0, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 2, 1, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 2, 2, _, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 2, j + 3, _, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 2, a + 3, _, _, h, _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 a))
  | J + 3, _, _, h, _, _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 J))

/-- **four_inj.** -/
theorem four_inj (u : V3) (h0 : four u 0 = .z) (h1 : four u 1 = .z) (h2 : four u 2 = .z) :
    u.a0 = .z ∧ u.a1 = .z ∧ u.a2 = .z := by
  revert h0 h1 h2
  obtain ⟨x, y, t⟩ := u
  cases x <;> cases y <;> cases t <;> decide

theorem mul_z (x : F4) : mul x .z = .z := by cases x <;> rfl
theorem z_mul (x : F4) : mul .z x = .z := rfl
theorem add_z (x : F4) : add x .z = x := by cases x <;> rfl
theorem add_self (x : F4) : add x x = .z := by cases x <;> rfl
theorem add_comm (x y : F4) : add x y = add y x := by cases x <;> cases y <;> rfl
theorem add_assoc (x y t : F4) : add (add x y) t = add x (add y t) := by cases x <;> cases y <;> cases t <;> rfl
theorem mul_comm (x y : F4) : mul x y = mul y x := by cases x <;> cases y <;> rfl
theorem mul_assoc (x y t : F4) : mul (mul x y) t = mul x (mul y t) := by cases x <;> cases y <;> cases t <;> rfl
theorem mul_add (x y t : F4) : mul x (add y t) = add (mul x y) (mul x t) := by
  cases x <;> cases y <;> cases t <;> rfl
theorem mul_o (x : F4) : mul x .o = x := by cases x <;> rfl

theorem pw_cases : ∀ c : Nat, pw c = .o ∨ pw c = .w ∨ pw c = .w2
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl rfl)
  | 2 => Or.inr (Or.inr rfl)
  | c + 3 => pw_cases c

theorem beqF_self (x : F4) : beqF x x = true := by cases x <;> rfl

/-- The F4 value of a bit. -/
def bf : Bool → F4
  | false => .z
  | true => .o

theorem bf_xor (a b : Bool) : bf (xor a b) = add (bf a) (bf b) := by cases a <;> cases b <;> rfl

end LibAccF4

#print axioms LibAccF4.add
#print axioms LibAccF4.mul
#print axioms LibAccF4.beqF
#print axioms LibAccF4.beqF_eq
#print axioms LibAccF4.pw
#print axioms LibAccF4.V3.get
#print axioms LibAccF4.four
#print axioms LibAccF4.stepV
#print axioms LibAccF4.four_step
#print axioms LibAccF4.four_inj
#print axioms LibAccF4.mul_z
#print axioms LibAccF4.z_mul
#print axioms LibAccF4.add_z
#print axioms LibAccF4.add_self
#print axioms LibAccF4.add_comm
#print axioms LibAccF4.add_assoc
#print axioms LibAccF4.mul_comm
#print axioms LibAccF4.mul_assoc
#print axioms LibAccF4.mul_add
#print axioms LibAccF4.mul_o
#print axioms LibAccF4.pw_cases
#print axioms LibAccF4.beqF_self
#print axioms LibAccF4.bf
#print axioms LibAccF4.bf_xor
