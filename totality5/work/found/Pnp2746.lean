/-
  T330 piece 2746. found/Pnp2746 -- W53s attack (a') symmetric depth 2, step S2: binomial coefficients mod 3 are
  periodic in the top argument. Lucas for p = 3 in full (luc3: c3 (3a + b) (3c + d) = c3 a c * c3 b d for b, d < 3,
  extending the case d = 2 of Pnp2602 by the step-3 Pascal rule c3_three), and from it, for j < 3^f,
  c3 (w + 3^f) j = c3 w j (c3_per), the mod 3 twin of Pnp2744.cb_per.
    * o_mul, z_mul, add_mul3, c3_low, e_a3, e_c3, luc3, split3, third_lt, pow3, three_add, c3_per.
  CIC dependence: none.
-/
import found.Pnp2602
import lib.Semi
namespace Found.Pnp2746
set_option autoImplicit false
open Found.Pnp2587 (F3 add mul)
open Found.Pnp2602 (c3)

theorem o_mul (x : F3) : mul F3.o x = x := by cases x <;> rfl
theorem z_mul (x : F3) : mul F3.z x = F3.z := by cases x <;> rfl
theorem add_mul3 (x y w : F3) : mul (add x y) w = add (mul x w) (mul y w) := by
  cases x <;> cases y <;> cases w <;> rfl

theorem c3_low (n : Nat) : forall d : Nat, d < 3 -> c3 (n + 3) d = c3 n d
  | 0, _ => by rw [Found.Pnp2602.c3_zero, Found.Pnp2602.c3_zero]
  | 1, _ => Found.Pnp2602.c3_r1 n
  | 2, _ => Found.Pnp2602.c3_r2 n
  | d + 3, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 3 d) h) (Nat.lt_irrefl 3)

theorem e_a3 (a b : Nat) : 3 * (a + 1) + b = 3 * a + b + 3 := by lib_nat
theorem e_c3 (c d : Nat) : 3 * (c + 1) + d = 3 * c + d + 3 := by lib_nat

/-- **Lucas for p = 3.** -/
theorem luc3 (b d : Nat) (hb : b < 3) (hd : d < 3) : forall (a c : Nat), c3 (3 * a + b) (3 * c + d) = mul (c3 a c) (c3 b d)
  | 0, 0 => by
    show c3 (0 + b) (0 + d) = mul F3.o (c3 b d)
    rw [Nat.zero_add, Nat.zero_add, o_mul]
  | 0, c + 1 => by
    show c3 (0 + b) (3 * (c + 1) + d) = mul F3.z (c3 b d)
    rw [Nat.zero_add, z_mul]
    apply Found.Pnp2602.c3_gt
    exact Nat.lt_of_lt_of_le hb (Nat.le_trans (Nat.le_add_left 3 (3 * c)) (Nat.le_add_right _ d))
  | a + 1, 0 => by
    rw [e_a3]
    show c3 (3 * a + b + 3) (0 + d) = mul (c3 (a + 1) 0) (c3 b d)
    rw [Nat.zero_add, c3_low _ d hd, Found.Pnp2602.c3_zero]
    have := luc3 b d hb hd a 0
    rw [Found.Pnp2602.c3_zero] at this
    have e0 : 3 * 0 + d = d := Nat.zero_add d
    rw [e0] at this
    exact this
  | a + 1, c + 1 => by
    rw [e_a3, e_c3, Found.Pnp2602.c3_three, luc3 b d hb hd a c, <- e_c3, luc3 b d hb hd a (c + 1), <- add_mul3]
    rfl

theorem split3 : forall w : Nat, Exists fun a => Exists fun b => b < 3 /\ w = 3 * a + b
  | 0 => ⟨0, 0, Nat.succ_pos 2, rfl⟩
  | w + 1 => by
    obtain ⟨a, b, hb, e⟩ := split3 w
    cases b with
    | zero => exact ⟨a, 1, Nat.succ_lt_succ (Nat.succ_pos 1), by rw [e]⟩
    | succ b =>
      cases b with
      | zero => exact ⟨a, 2, Nat.lt_succ_self 2, by rw [e]⟩
      | succ b =>
        cases b with
        | zero => exact ⟨a + 1, 0, Nat.succ_pos 2, by rw [e]; show 3 * a + 2 + 1 = 3 * (a + 1) + 0; lib_nat⟩
        | succ b => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 3 b) hb) (Nat.lt_irrefl 3)

theorem third_lt (c d P : Nat) (h : 3 * c + d < 3 * P) : c < P := by
  cases Nat.lt_or_ge c P with
  | inl h1 => exact h1
  | inr h1 =>
    have h2 : 3 * P ≤ 3 * c + d := Nat.le_trans (Nat.mul_le_mul_left 3 h1) (Nat.le_add_right _ _)
    exact absurd (Nat.lt_of_lt_of_le h h2) (Nat.lt_irrefl _)

theorem pow3 (f : Nat) : 3 ^ (f + 1) = 3 * 3 ^ f := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem three_add (a P b : Nat) : 3 * a + b + 3 * P = 3 * (a + P) + b := by lib_nat

/-- **Binomials mod 3 are periodic in the top argument.** -/
theorem c3_per : forall (f w j : Nat), j < 3 ^ f -> c3 (w + 3 ^ f) j = c3 w j
  | 0, w, j, h => by
    cases j with
    | zero => rw [Found.Pnp2602.c3_zero, Found.Pnp2602.c3_zero]
    | succ j => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)
  | f + 1, w, j, h => by
    rw [pow3] at h
    rw [pow3]
    obtain ⟨a, b, hb, ew⟩ := split3 w
    obtain ⟨c, d, hd, ej⟩ := split3 j
    have hc : c < 3 ^ f := third_lt c d (3 ^ f) (by rw [<- ej]; exact h)
    rw [ew, ej, three_add, luc3 b d hb hd, luc3 b d hb hd, c3_per f a c hc]

end Found.Pnp2746

#print axioms Found.Pnp2746.o_mul
#print axioms Found.Pnp2746.z_mul
#print axioms Found.Pnp2746.add_mul3
#print axioms Found.Pnp2746.c3_low
#print axioms Found.Pnp2746.e_a3
#print axioms Found.Pnp2746.e_c3
#print axioms Found.Pnp2746.luc3
#print axioms Found.Pnp2746.split3
#print axioms Found.Pnp2746.third_lt
#print axioms Found.Pnp2746.pow3
#print axioms Found.Pnp2746.three_add
#print axioms Found.Pnp2746.c3_per
