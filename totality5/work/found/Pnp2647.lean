/-
  T330 piece 2647. found/Pnp2647 -- W53s attack (l), step l3: the block substitution and the linear sums.
  Inputs 0 .. W B - 1 are cut into B windows of width W. loc W j gives (window, offset) by counting (no division).
  The substitution xs sel B W y sets input W b + r (b < B) to y b when the block selector sel b marks r, and to true
  otherwise. For every coefficient function a the linear sum splits exactly (lsum_xs):
      lsum a (xs y) (W B) = lsum (bsum a) y B + rsum a B,
  where bsum a b is the sum of a over the marked inputs of window b and rsum a B the sum over the unmarked ones.
    * sumF, lsum_sumF, sumF_split, loc, loc_off, loc_base, xs, xs_at, cond_split, sumF_add, sumF_congr, bsum, rsum,
      win_sum, lsum_xs.
  CIC dependence: none.
-/
import found.Pnp2646
namespace Found.Pnp2647
set_option autoImplicit false
open Found.Pnp2578 (lsum)

def sumF (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumF f n + f n

theorem lsum_sumF (a : Nat -> Nat) (x : Nat -> Bool) : forall n, lsum a x n = sumF (fun j => cond (x j) (a j) 0) n
  | 0 => rfl
  | n + 1 => by
    show lsum a x n + cond (x n) (a n) 0 = sumF _ n + cond (x n) (a n) 0
    rw [lsum_sumF a x n]

theorem sumF_split (f : Nat -> Nat) (n : Nat) : forall W, sumF f (n + W) = sumF f n + sumF (fun r => f (n + r)) W
  | 0 => rfl
  | W + 1 => by
    show sumF f (n + W) + f (n + W) = sumF f n + (sumF (fun r => f (n + r)) W + f (n + W))
    rw [sumF_split f n W, Nat.add_assoc]

theorem sumF_add (f g : Nat -> Nat) : forall n, sumF (fun j => f j + g j) n = sumF f n + sumF g n
  | 0 => rfl
  | n + 1 => by
    show sumF _ n + (f n + g n) = sumF f n + f n + (sumF g n + g n)
    rw [sumF_add f g n]; lib_nat

theorem sumF_congr (f g : Nat -> Nat) : forall n, (forall j, j < n -> f j = g j) -> sumF f n = sumF g n
  | 0, _ => rfl
  | n + 1, h => by
    show sumF f n + f n = sumF g n + g n
    rw [sumF_congr f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

/-- (window, offset) of input j, windows of width W. -/
def loc (W : Nat) : Nat -> Prod Nat Nat
  | 0 => (0, 0)
  | j + 1 => cond (Nat.beq ((loc W j).2 + 1) W) ((loc W j).1 + 1, 0) ((loc W j).1, (loc W j).2 + 1)

theorem loc_off (W b : Nat) (h0 : loc W (W * b) = (b, 0)) : forall r, r < W -> loc W (W * b + r) = (b, r)
  | 0, _ => h0
  | r + 1, hr => by
    show cond (Nat.beq ((loc W (W * b + r)).2 + 1) W) ((loc W (W * b + r)).1 + 1, 0)
      ((loc W (W * b + r)).1, (loc W (W * b + r)).2 + 1) = (b, r + 1)
    rw [loc_off W b h0 r (Nat.lt_of_succ_lt hr), Found.Pnp2643.beq_lt (r + 1) W hr]
    rfl

theorem loc_base (W' : Nat) : forall b, loc (W' + 1) ((W' + 1) * b) = (b, 0)
  | 0 => rfl
  | b + 1 => by
    show loc (W' + 1) ((W' + 1) * b + W' + 1) = (b + 1, 0)
    show cond (Nat.beq ((loc (W' + 1) ((W' + 1) * b + W')).2 + 1) (W' + 1))
      ((loc (W' + 1) ((W' + 1) * b + W')).1 + 1, 0)
      ((loc (W' + 1) ((W' + 1) * b + W')).1, (loc (W' + 1) ((W' + 1) * b + W')).2 + 1) = (b + 1, 0)
    rw [loc_off (W' + 1) b (loc_base W' b) W' (Nat.lt_succ_self W'), Found.Pnp2643.beq_self]
    rfl

/-- The block substitution. -/
def xs (sel : Nat -> Nat -> Bool) (B W : Nat) (y : Nat -> Bool) (j : Nat) : Bool :=
  cond (Nat.blt (loc W j).1 B) (cond (sel (loc W j).1 (loc W j).2) (y (loc W j).1) true) true

theorem xs_at (sel : Nat -> Nat -> Bool) (B W' : Nat) (y : Nat -> Bool) (b r : Nat) (hb : b < B) (hr : r < W' + 1) :
    xs sel B (W' + 1) y ((W' + 1) * b + r) = cond (sel b r) (y b) true := by
  unfold xs
  rw [loc_off (W' + 1) b (loc_base W' b) r hr]
  show cond (Nat.blt b B) _ true = _
  rw [Found.Pnp2558.blt_lt b B hb]
  rfl

theorem cond_split (s yb : Bool) (v : Nat) :
    cond (cond s yb true) v 0 = cond yb (cond s v 0) 0 + cond s 0 v := by
  cases s with
  | true => cases yb <;> rfl
  | false => cases yb <;> exact (Nat.zero_add v).symm

/-- Sum of a over the marked inputs of window b. -/
def bsum (sel : Nat -> Nat -> Bool) (W : Nat) (a : Nat -> Nat) (b : Nat) : Nat :=
  sumF (fun r => cond (sel b r) (a (W * b + r)) 0) W

/-- Sum of a over the unmarked inputs of the first B windows. -/
def rsum (sel : Nat -> Nat -> Bool) (W : Nat) (a : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | B + 1 => rsum sel W a B + sumF (fun r => cond (sel B r) 0 (a (W * B + r))) W

theorem win_sum (sel : Nat -> Nat -> Bool) (B W' : Nat) (y : Nat -> Bool) (a : Nat -> Nat) (b : Nat) (hb : b < B) :
    sumF (fun r => cond (xs sel B (W' + 1) y ((W' + 1) * b + r)) (a ((W' + 1) * b + r)) 0) (W' + 1) =
      cond (y b) (bsum sel (W' + 1) a b) 0 + sumF (fun r => cond (sel b r) 0 (a ((W' + 1) * b + r))) (W' + 1) := by
  rw [sumF_congr _ (fun r => cond (y b) (cond (sel b r) (a ((W' + 1) * b + r)) 0) 0 + cond (sel b r) 0 (a ((W' + 1) * b + r)))
    (W' + 1) (fun r hr => by rw [xs_at sel B W' y b r hb hr]; exact cond_split _ _ _), sumF_add]
  unfold bsum
  cases y b with
  | true => rfl
  | false =>
    show sumF (fun _ => 0) (W' + 1) + _ = 0 + _
    have z : forall n, sumF (fun _ => 0) n = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => show sumF _ n + 0 = 0; rw [ih]
    rw [z]

/-- **The linear sum after the block substitution.** -/
theorem lsum_xs (sel : Nat -> Nat -> Bool) (W' : Nat) (y : Nat -> Bool) (a : Nat -> Nat) (B : Nat) :
    forall B0, B0 ≤ B -> lsum a (xs sel B (W' + 1) y) ((W' + 1) * B0) =
      lsum (bsum sel (W' + 1) a) y B0 + rsum sel (W' + 1) a B0
  | 0, _ => rfl
  | B0 + 1, hB => by
    rw [lsum_sumF, lsum_sumF]
    show sumF _ ((W' + 1) * B0 + (W' + 1)) = sumF _ B0 + cond (y B0) (bsum sel (W' + 1) a B0) 0 +
      (rsum sel (W' + 1) a B0 + sumF (fun r => cond (sel B0 r) 0 (a ((W' + 1) * B0 + r))) (W' + 1))
    rw [sumF_split, win_sum sel B W' y a B0 hB]
    have ih := lsum_xs sel W' y a B B0 (Nat.le_of_succ_le hB)
    rw [lsum_sumF, lsum_sumF] at ih
    rw [ih]
    lib_nat

end Found.Pnp2647

#print axioms Found.Pnp2647.lsum_sumF
#print axioms Found.Pnp2647.sumF_split
#print axioms Found.Pnp2647.sumF_add
#print axioms Found.Pnp2647.sumF_congr
#print axioms Found.Pnp2647.loc_off
#print axioms Found.Pnp2647.loc_base
#print axioms Found.Pnp2647.xs_at
#print axioms Found.Pnp2647.cond_split
#print axioms Found.Pnp2647.win_sum
#print axioms Found.Pnp2647.lsum_xs
