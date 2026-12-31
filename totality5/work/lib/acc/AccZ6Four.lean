/-
  lib/acc/AccZ6Four.lean — T46 shared library, P vs NP cell 5' (round 929a, W65 route (f), part 1). **Linear algebra of
  Z_3 Fourier over F_4 for MOD_6 gates.** On triples V3: addV, smulV, shiftV with four_add, four_smul and
  four_shift_all (the Fourier coefficient of a shift by a is w^(2 j a) times the old one), and V3.ext. Lean 4 core
  only, proofs by finite case analysis on F4, no axioms.
-/
import lib.acc.AccM3Lf
namespace LibAccZ6Four
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (pw_add3)

def addV (u v : V3) : V3 := ⟨add u.a0 v.a0, add u.a1 v.a1, add u.a2 v.a2⟩
def smulV (c : F4) (u : V3) : V3 := ⟨mul c u.a0, mul c u.a1, mul c u.a2⟩
def shiftV (a : Nat) (u : V3) : V3 := ⟨u.get a, u.get (1 + a), u.get (2 + a)⟩

theorem V3.ext (u v : V3) (h0 : u.get 0 = v.get 0) (h1 : u.get 1 = v.get 1) (h2 : u.get 2 = v.get 2) : u = v := by
  obtain ⟨x, y, t⟩ := u
  obtain ⟨x', y', t'⟩ := v
  have e0 : x = x' := h0
  have e1 : y = y' := h1
  have e2 : t = t' := h2
  rw [e0, e1, e2]

theorem add_mul' (x y c : F4) : mul (add x y) c = add (mul x c) (mul y c) := by
  cases x <;> cases y <;> cases c <;> rfl

theorem swap4 (a b c d : F4) : add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem four_add (u v : V3) (j : Nat) : four (addV u v) j = add (four u j) (four v j) := by
  obtain ⟨x0, x1, x2⟩ := u
  obtain ⟨y0, y1, y2⟩ := v
  show add (add (add x0 y0) (mul (add x1 y1) (pw j))) (mul (add x2 y2) (pw (2 * j)))
    = add (add (add x0 (mul x1 (pw j))) (mul x2 (pw (2 * j)))) (add (add y0 (mul y1 (pw j))) (mul y2 (pw (2 * j))))
  rw [add_mul', add_mul', swap4 x0 y0, swap4]

theorem four_smul (c : F4) (u : V3) : ∀ j, j < 3 → four (smulV c u) j = mul c (four u j)
  | 0, _ => by obtain ⟨x, y, t⟩ := u; cases c <;> cases x <;> cases y <;> cases t <;> rfl
  | 1, _ => by obtain ⟨x, y, t⟩ := u; cases c <;> cases x <;> cases y <;> cases t <;> rfl
  | 2, _ => by obtain ⟨x, y, t⟩ := u; cases c <;> cases x <;> cases y <;> cases t <;> rfl
  | j + 3, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))

theorem four_shift : ∀ (a j : Nat), a < 3 → j < 3 → ∀ u : V3, four (shiftV a u) j = mul (pw (2 * j * a)) (four u j)
  | 0, 0, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 1, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, 2, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 0, j + 3, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 1, 0, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 1, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, 2, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 1, j + 3, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | 2, 0, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 1, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, 2, _, _, ⟨x, y, t⟩ => by cases x <;> cases y <;> cases t <;> rfl
  | 2, j + 3, _, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
  | a + 3, _, h, _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 a))

theorem shiftV3 (a : Nat) (u : V3) : shiftV (a + 3) u = shiftV a u := rfl

theorem four_shift_all (j : Nat) (hj : j < 3) : ∀ (a : Nat) (u : V3),
    four (shiftV a u) j = mul (pw (2 * j * a)) (four u j)
  | 0, u => four_shift 0 j (by decide) hj u
  | 1, u => four_shift 1 j (by decide) hj u
  | 2, u => four_shift 2 j (by decide) hj u
  | a + 3, u => by
    have e : 2 * j * (a + 3) = 2 * j * a + 3 * (2 * j) := by lib_nat
    rw [shiftV3, e, pw_add3]
    exact four_shift_all j hj a u

end LibAccZ6Four

#print axioms LibAccZ6Four.addV
#print axioms LibAccZ6Four.smulV
#print axioms LibAccZ6Four.shiftV
#print axioms LibAccZ6Four.V3.ext
#print axioms LibAccZ6Four.add_mul'
#print axioms LibAccZ6Four.swap4
#print axioms LibAccZ6Four.four_add
#print axioms LibAccZ6Four.four_smul
#print axioms LibAccZ6Four.four_shift
#print axioms LibAccZ6Four.shiftV3
#print axioms LibAccZ6Four.four_shift_all
