/-
  T330 piece 330. found/Pnp330 -- the branching search for 3-CNF beats exhaustive search:
  at most 15^k * 8 leaves on 4k + r variables (r <= 3), against 16^k * 2^r assignments
  (route W, algorithmic side).

  B(m+4) <= 15 B(m) (B_four): for m = 0, 1, 2 by computation (15 <= 15, 28 <= 30, 52 <= 60), and
  for m + 3 from the three previous cases, since B(m+7) - 1 = B(m+6) + B(m+5) + B(m+4) and
  B(m+3) - 1 = B(m+2) + B(m+1) + B(m). Iterating, B(4k + r) <= T k (B r) = 15^k B(r) (B_block), and B(r) <= 8
  for r <= 3. With Pnp328 lv_empty the search on a 3-CNF over 4k + r variables has at most
  15^k * 8 leaves (lv_fast).
    * T; mul_add', mul15_le, B_four, T_mono, B_block, B_small, lv_fast.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp329

namespace Found.Pnp330

open Found.RootComp (CNF)
open Found.Pnp327 (lv)
open Found.Pnp328 (Dist VB B lv_empty)

theorem mul_add' (k a : Nat) : forall b, k * (a + b) = k * a + k * b
  | 0 => rfl
  | b + 1 => by
    show k * (a + b) + k = k * a + (k * b + k)
    rw [mul_add' k a b, Nat.add_assoc]

theorem mul15_le (a b : Nat) (h : a <= b) : 15 * a <= 15 * b := by
  have ⟨d, e⟩ := Nat.le.dest h
  rw [<- e, mul_add']
  exact Nat.le_add_right _ _

theorem B_four : forall m, B (m + 4) <= 15 * B m
  | 0 => Nat.le_refl 15
  | 1 => Nat.le_succ_of_le (Nat.le_succ 28)
  | 2 => Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 52) (Nat.le_add_right 53 7))
  | m + 3 => by
    show B (m + 6) + B (m + 5) + B (m + 4) + 1 <= 15 * (B (m + 2) + B (m + 1) + B m + 1)
    rw [mul_add', mul_add', mul_add']
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (B_four (m + 2)) (B_four (m + 1))) (B_four m))
      (Nat.le_add_left 1 14)

/-- T k x = 15^k * x. -/
def T : Nat -> Nat -> Nat
  | 0, x => x
  | k + 1, x => 15 * T k x

theorem T_mono (a b : Nat) (h : a <= b) : forall k, T k a <= T k b
  | 0 => h
  | k + 1 => mul15_le _ _ (T_mono a b h k)

theorem B_block (r : Nat) : forall k, B (4 * k + r) <= T k (B r)
  | 0 => by
    show B (0 + r) <= B r
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | k + 1 => by
    show B (4 * k + 4 + r) <= 15 * T k (B r)
    rw [Nat.add_right_comm]
    exact Nat.le_trans (B_four (4 * k + r)) (mul15_le _ _ (B_block r k))

theorem B_small : forall r, r <= 3 -> B r <= 8
  | 0, _ => Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right 2 6))
  | 1, _ => Nat.le_add_right 2 6
  | 2, _ => Nat.le_add_right 4 4
  | 3, _ => Nat.le_refl 8
  | r + 4, h => absurd (Nat.le_trans (Nat.le_add_left 4 r) h) (Nat.not_succ_le_self 3)

/-- The search on a 3-CNF over 4k + r variables (r <= 3) has at most 15^k * 8 leaves. -/
theorem lv_fast (F : CNF) (k r : Nat) (hr : r <= 3)
    (hF : forall C, C ∈ F -> Dist C /\ VB (4 * k + r) C /\ C.length <= 3) (t : Nat) :
    lv F t (fun _ => none) <= T k 8 :=
  Nat.le_trans (lv_empty F (4 * k + r) hF t) (Nat.le_trans (B_block r k) (T_mono _ _ (B_small r hr) k))

end Found.Pnp330

#print axioms Found.Pnp330.mul_add'
#print axioms Found.Pnp330.mul15_le
#print axioms Found.Pnp330.B_four
#print axioms Found.Pnp330.T_mono
#print axioms Found.Pnp330.B_block
#print axioms Found.Pnp330.B_small
#print axioms Found.Pnp330.lv_fast
