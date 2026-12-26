/-
  T330 piece 2825. found/Pnp2825 -- W53s attack (b1), step b1-1: separation is invariant under an adjacent swap.
  sw k exchanges the inputs k and k+1 and fixes every other index; it is its own inverse (sw_sw). For n >= k+2 the
  linear sums and AND do not change when both the coefficients and the input are read through sw k (lsum_sw,
  andB_sw). So if a list of gates separates AND on n inputs, the list with every gate's coefficients read through
  sw k also separates AND (sep_swap). This is the first tool for counting a separating list's images under input
  permutations (attack b1, PNP_67).
    * beq_self, beq_lt, beq_succ_self, sw, sw_lt, sw_k, sw_k1, sw_ge, sw_sw, lsum_congr2, idS3, lsum_sw, andB_congr,
      andB_sw, swG, cnt_swG, sep_swap.
  CIC dependence: none.
-/
import found.Pnp2824
namespace Found.Pnp2825
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Sep)

theorem beq_self : forall k : Nat, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => beq_self k

theorem beq_lt : forall i k : Nat, i < k -> Nat.beq i k = false
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | i + 1, k + 1, h => beq_lt i k (Nat.lt_of_succ_lt_succ h)

theorem beq_gt (i k : Nat) (h : k < i) : Nat.beq i k = false := by
  revert i
  induction k with
  | zero => intro i h; cases i with
    | zero => exact absurd h (Nat.lt_irrefl _)
    | succ i => rfl
  | succ k ih => intro i h; cases i with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem beq_succ_self (k : Nat) : Nat.beq (k + 1) k = false := beq_gt (k + 1) k (Nat.lt_succ_self k)

theorem eq_of_beq : forall i k : Nat, Nat.beq i k = true -> i = k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | i + 1, k + 1, h => congrArg Nat.succ (eq_of_beq i k h)

/-- Exchange k and k+1. -/
def sw (k i : Nat) : Nat := cond (Nat.beq i k) (k + 1) (cond (Nat.beq i (k + 1)) k i)

theorem sw_lt (k i : Nat) (h : i < k) : sw k i = i := by
  unfold sw
  rw [beq_lt i k h, beq_lt i (k + 1) (Nat.lt_succ_of_lt h)]
  rfl

theorem sw_k (k : Nat) : sw k k = k + 1 := by
  unfold sw; rw [beq_self k]; rfl

theorem sw_k1 (k : Nat) : sw k (k + 1) = k := by
  unfold sw; rw [beq_succ_self k, beq_self (k + 1)]; rfl

theorem sw_ge (k i : Nat) (h : k + 1 < i) : sw k i = i := by
  unfold sw
  rw [beq_gt i k (Nat.lt_trans (Nat.lt_succ_self k) h), beq_gt i (k + 1) h]
  rfl

theorem sw_sw (k i : Nat) : sw k (sw k i) = i := by
  cases h1 : Nat.beq i k with
  | true =>
    have e := eq_of_beq i k h1
    subst e
    rw [sw_k, sw_k1]
  | false =>
    cases h2 : Nat.beq i (k + 1) with
    | true =>
      have e := eq_of_beq i (k + 1) h2
      subst e
      rw [sw_k1, sw_k]
    | false =>
      have e : sw k i = i := by unfold sw; rw [h1, h2]; rfl
      rw [e, e]

theorem lsum_congr2 (a b : Nat -> Nat) (x y : Nat -> Bool) : forall n, (forall i, i < n -> a i = b i) ->
    (forall i, i < n -> x i = y i) -> lsum a x n = lsum b y n
  | 0, _, _ => rfl
  | n + 1, ha, hx => by
    show lsum a x n + cond (x n) (a n) 0 = lsum b y n + cond (y n) (b n) 0
    rw [lsum_congr2 a b x y n (fun i hi => ha i (Nat.le_succ_of_le hi)) (fun i hi => hx i (Nat.le_succ_of_le hi)),
      ha n (Nat.lt_succ_self n), hx n (Nat.lt_succ_self n)]

theorem idS3 (A p q : Nat) : A + p + q = A + q + p := by lib_nat

/-- **Sums do not change under the swap.** -/
theorem lsum_sw (a : Nat -> Nat) (x : Nat -> Bool) (k : Nat) : forall r : Nat,
    lsum (fun i => a (sw k i)) (fun i => x (sw k i)) (k + 2 + r) = lsum a x (k + 2 + r)
  | 0 => by
    show lsum (fun i => a (sw k i)) (fun i => x (sw k i)) k + cond (x (sw k k)) (a (sw k k)) 0 +
        cond (x (sw k (k + 1))) (a (sw k (k + 1))) 0 = lsum a x k + cond (x k) (a k) 0 + cond (x (k + 1)) (a (k + 1)) 0
    rw [sw_k, sw_k1, lsum_congr2 (fun i => a (sw k i)) a (fun i => x (sw k i)) x k
      (fun i hi => by show a (sw k i) = a i; rw [sw_lt k i hi]) (fun i hi => by show x (sw k i) = x i; rw [sw_lt k i hi])]
    exact idS3 _ _ _
  | r + 1 => by
    show lsum (fun i => a (sw k i)) (fun i => x (sw k i)) (k + 2 + r) + cond (x (sw k (k + 2 + r))) (a (sw k (k + 2 + r))) 0 =
      lsum a x (k + 2 + r) + cond (x (k + 2 + r)) (a (k + 2 + r)) 0
    rw [lsum_sw a x k r, sw_ge k (k + 2 + r) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) (Nat.le_add_right _ _))]

theorem andB_congr (x y : Nat -> Bool) : forall n, (forall i, i < n -> x i = y i) -> LibAccDagAnd.andB x n = LibAccDagAnd.andB y n
  | 0, _ => rfl
  | n + 1, h => by
    show (LibAccDagAnd.andB x n && x n) = (LibAccDagAnd.andB y n && y n)
    rw [andB_congr x y n (fun i hi => h i (Nat.le_succ_of_le hi)), h n (Nat.lt_succ_self n)]

theorem band3 (A p q : Bool) : (A && p && q) = (A && q && p) := by
  cases A <;> cases p <;> cases q <;> rfl

theorem andB_sw (x : Nat -> Bool) (k : Nat) : forall r : Nat,
    LibAccDagAnd.andB (fun i => x (sw k i)) (k + 2 + r) = LibAccDagAnd.andB x (k + 2 + r)
  | 0 => by
    show (LibAccDagAnd.andB (fun i => x (sw k i)) k && x (sw k k) && x (sw k (k + 1))) =
      (LibAccDagAnd.andB x k && x k && x (k + 1))
    rw [sw_k, sw_k1, andB_congr (fun i => x (sw k i)) x k (fun i hi => by show x (sw k i) = x i; rw [sw_lt k i hi])]
    exact band3 _ _ _
  | r + 1 => by
    show (LibAccDagAnd.andB (fun i => x (sw k i)) (k + 2 + r) && x (sw k (k + 2 + r))) =
      (LibAccDagAnd.andB x (k + 2 + r) && x (k + 2 + r))
    rw [andB_sw x k r, sw_ge k (k + 2 + r) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) (Nat.le_add_right _ _))]

/-- A gate read through the swap. -/
def swG (k : Nat) (g : Gate) : Gate := (fun i => g.1 (sw k i), g.2)

theorem cnt_swG (k r : Nat) (x : Nat -> Bool) : forall gs : List Gate,
    cnt (k + 2 + r) x (gs.map (swG k)) = cnt (k + 2 + r) (fun i => x (sw k i)) gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum (fun i => g.1 (sw k i)) x (k + 2 + r))) 1 0 + cnt (k + 2 + r) x (gs.map (swG k)) =
      cond (g.2 (lsum g.1 (fun i => x (sw k i)) (k + 2 + r))) 1 0 + cnt (k + 2 + r) (fun i => x (sw k i)) gs
    have e : lsum (fun i => g.1 (sw k i)) x (k + 2 + r) = lsum g.1 (fun i => x (sw k i)) (k + 2 + r) := by
      rw [← lsum_sw g.1 (fun i => x (sw k i)) k r]
      exact lsum_congr2 _ _ _ _ _ (fun _ _ => rfl) (fun i _ => by show x i = x (sw k (sw k i)); rw [sw_sw])
    rw [e, cnt_swG k r x gs]

/-- **Separation survives an adjacent swap of the inputs.** -/
theorem sep_swap (k r : Nat) (gs : List Gate) (h : Sep (k + 2 + r) gs) : Sep (k + 2 + r) (gs.map (swG k)) := by
  intro x y hx hy he
  apply h (fun i => x (sw k i)) (fun i => y (sw k i)) (by rw [andB_sw x k r]; exact hx) (by rw [andB_sw y k r]; exact hy)
  rw [← cnt_swG k r x gs, ← cnt_swG k r y gs]
  exact he

end Found.Pnp2825

#print axioms Found.Pnp2825.beq_self
#print axioms Found.Pnp2825.beq_lt
#print axioms Found.Pnp2825.beq_gt
#print axioms Found.Pnp2825.beq_succ_self
#print axioms Found.Pnp2825.eq_of_beq
#print axioms Found.Pnp2825.sw_lt
#print axioms Found.Pnp2825.sw_k
#print axioms Found.Pnp2825.sw_k1
#print axioms Found.Pnp2825.sw_ge
#print axioms Found.Pnp2825.sw_sw
#print axioms Found.Pnp2825.lsum_congr2
#print axioms Found.Pnp2825.idS3
#print axioms Found.Pnp2825.lsum_sw
#print axioms Found.Pnp2825.andB_congr
#print axioms Found.Pnp2825.band3
#print axioms Found.Pnp2825.andB_sw
#print axioms Found.Pnp2825.cnt_swG
#print axioms Found.Pnp2825.sep_swap
