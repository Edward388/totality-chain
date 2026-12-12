/-
  hodge/DivHand.lean — T41 cycle 1934 (goal G862d, tool): Nat division by hand from the axiom-free unfoldings
  Nat.div.eq_def and Nat.div.go.eq_def (core's Nat.div_add_mod and its consequences use simp).
    go_val    the fuelled loop returns q on r + q·y with r < y
    div_val   (r + q·y) / y = q for r < y
    mul_div'  (q·y) / y = q
  Lean 4 core plus hodge/ModHand; no axioms.
-/
import hodge.ModHand
import lib.Semi

namespace DivHand
open ModHand

theorem go_arg (y : Nat) (hy : 0 < y) (F x x' : Nat) (h : x < F) (h' : x' < F) (e : x = x') :
    Nat.div.go y hy F x h = Nat.div.go y hy F x' h' := by
  subst e; rfl

theorem go_val (y : Nat) (hy : 0 < y) (r : Nat) (hr : r < y) :
    ∀ (q F : Nat) (h : r + q * y < F), Nat.div.go y hy F (r + q * y) h = q
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, F + 1, h => by
    rw [Nat.div.go.eq_def]
    show (if hyx : y ≤ r + 0 * y then Nat.div.go y hy F (r + 0 * y - y) _ + 1 else 0) = 0
    have hn : ¬ (y ≤ r + 0 * y) := fun hle => by
      have e : r + 0 * y = r := by lib_nat
      rw [e] at hle
      exact Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr hle)
    rw [dite_eq_right hn]
  | q + 1, F + 1, h => by
    rw [Nat.div.go.eq_def]
    show (if hyx : y ≤ r + (q + 1) * y then Nat.div.go y hy F (r + (q + 1) * y - y) _ + 1 else 0) = q + 1
    have hle : y ≤ r + (q + 1) * y := by
      rw [show r + (q + 1) * y = y + (r + q * y) by lib_nat]
      exact Nat.le_add_right y _
    rw [dite_eq_left hle]
    have e : r + (q + 1) * y - y = r + q * y := by
      rw [show r + (q + 1) * y = (r + q * y) + y by lib_nat]
      exact add_sub' (r + q * y) y
    have h2 : r + q * y < F := by
      have h' : r + (q + 1) * y - y < F :=
        Nat.div_rec_fuel_lemma hy hle h
      rw [e] at h'
      exact h'
    rw [go_arg y hy F _ (r + q * y) _ h2 e, go_val y hy r hr q F h2]

theorem div_val (y : Nat) (hy : 0 < y) (r q : Nat) (hr : r < y) : (r + q * y) / y = q := by
  show Nat.div (r + q * y) y = q
  rw [Nat.div.eq_def]
  show (if hy' : 0 < y then Nat.div.go y hy' (r + q * y + 1) (r + q * y) (Nat.lt_succ_self _) else 0) = q
  rw [dite_eq_left hy]
  exact go_val y hy r hr q _ _

theorem mul_div' (y : Nat) (hy : 0 < y) (q : Nat) : (q * y) / y = q := by
  have e := div_val y hy 0 q hy
  rw [show 0 + q * y = q * y by lib_nat] at e
  exact e

end DivHand

#print axioms DivHand.go_arg
#print axioms DivHand.go_val
#print axioms DivHand.div_val
#print axioms DivHand.mul_div'
