/-
  T330 piece 2649. found/Pnp2649 -- W53s attack (l), step l4a: AND survives the block substitution.
  If every block selector sel b (b < B) marks some offset below W, then AND of the W B substituted inputs is AND of
  the B block variables (and_xs). A window contributes the AND of y_b over its marked offsets and true elsewhere,
  which is y_b when the block is nonempty (and_win).
    * andB_split, and_win, and_xs.
  CIC dependence: none.
-/
import found.Pnp2648
namespace Found.Pnp2649
set_option autoImplicit false
open LibAccDagAnd (andB)
open Found.Pnp2647 (xs xs_at)

theorem and_assoc' (a b c : Bool) : (a && (b && c)) = ((a && b) && c) := by cases a <;> cases b <;> rfl

theorem andB_split (x : Nat -> Bool) (n : Nat) : forall W, andB x (n + W) = (andB x n && andB (fun r => x (n + r)) W)
  | 0 => by show andB x n = (andB x n && true); cases andB x n <;> rfl
  | W + 1 => by
    show (andB x (n + W) && x (n + W)) = (andB x n && (andB (fun r => x (n + r)) W && x (n + W)))
    rw [andB_split x n W, and_assoc']

/-- AND over a window: y_b on the marked offsets, true elsewhere. -/
theorem and_win (s : Nat -> Bool) (yb : Bool) : forall W, andB (fun r => cond (s r) yb true) W = (!(Found.Pnp2643.anyB s W) || yb)
  | 0 => rfl
  | W + 1 => by
    show (andB (fun r => cond (s r) yb true) W && cond (s W) yb true) = (!(s W || Found.Pnp2643.anyB s W) || yb)
    rw [and_win s yb W]
    cases s W <;> cases Found.Pnp2643.anyB s W <;> cases yb <;> rfl

theorem andB_congr (x z : Nat -> Bool) : forall W, (forall r, r < W -> x r = z r) -> andB x W = andB z W
  | 0, _ => rfl
  | W + 1, h => by
    show (andB x W && x W) = (andB z W && z W)
    rw [andB_congr x z W (fun r hr => h r (Nat.lt_succ_of_lt hr)), h W (Nat.lt_succ_self W)]

/-- **AND of the substituted inputs is AND of the block variables.** -/
theorem and_xs (sel : Nat -> Nat -> Bool) (W' : Nat) (y : Nat -> Bool) (B : Nat)
    (hne : forall b, b < B -> Found.Pnp2643.anyB (sel b) (W' + 1) = true) :
    forall B0, B0 ≤ B -> andB (xs sel B (W' + 1) y) ((W' + 1) * B0) = andB y B0
  | 0, _ => rfl
  | B0 + 1, hB => by
    show andB (xs sel B (W' + 1) y) ((W' + 1) * B0 + (W' + 1)) = (andB y B0 && y B0)
    rw [andB_split, and_xs sel W' y B hne B0 (Nat.le_of_succ_le hB),
      andB_congr _ (fun r => cond (sel B0 r) (y B0) true) (W' + 1) (fun r hr => xs_at sel B W' y B0 r hB hr),
      and_win, hne B0 hB]
    cases y B0 <;> rfl

end Found.Pnp2649

#print axioms Found.Pnp2649.and_assoc'
#print axioms Found.Pnp2649.andB_split
#print axioms Found.Pnp2649.and_win
#print axioms Found.Pnp2649.andB_congr
#print axioms Found.Pnp2649.and_xs
