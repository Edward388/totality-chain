/-
  T330 piece 2619. found/Pnp2619 -- W53s attack (b), step b3 tools: parities of linear sums under substitution.
  od v is the parity of v (true = odd). The parity of a linear sum lsum a z m changes in three controlled ways:
  updating one coordinate j < m flips it by a_j (z_j XOR v) (od_upd), adding c times another coefficient vector adds
  c times that parity (od_lin), and adding t at coordinate j adds t z_j when j < m and nothing otherwise
  (od_delta, lsum_delta_ge). With and_all / all_and for andB these are the tools for the substitution step b3.
    * od, od_add, od_succ, od_mul, upd, le_ne_lt, lsum_congr, od_upd, upd_ge, od_lin, dlt, lsum_delta_ge, od_delta,
      and_all, all_and.
  CIC dependence: none.
-/
import found.Pnp2617
namespace Found.Pnp2619
set_option autoImplicit false
open LibAccDagAnd (andB)
open Found.Pnp2578 (lsum)
open Found.Pnp2595 (ev)

def od (v : Nat) : Bool := !(ev v)

theorem od_add (u w : Nat) : od (u + w) = xor (od u) (od w) := by
  unfold od; rw [Found.Pnp2614.ev_add]; cases ev u <;> cases ev w <;> rfl

theorem od_succ (m : Nat) : od (m + 1) = !(od m) := by
  unfold od; rw [Found.Pnp2602.ev_succ]

theorem od_mul (c : Nat) : forall A : Nat, od (c * A) = (od c && od A)
  | 0 => by show od 0 = (od c && false); cases od c <;> rfl
  | A + 1 => by
    show od (c * A + c) = (od c && od (A + 1))
    rw [od_add, od_mul c A, od_succ]; cases od c <;> cases od A <;> rfl

theorem od_cond (b : Bool) (x : Nat) : od (cond b x 0) = (b && od x) := by cases b <;> rfl

def upd (z : Nat -> Bool) (j : Nat) (v : Bool) : Nat -> Bool := fun i => cond (Nat.beq i j) v (z i)

theorem le_ne_lt : forall j m : Nat, j ≤ m -> Nat.beq m j = false -> j < m := by
  intro j
  induction j with
  | zero =>
    intro m _ h
    cases m with
    | zero => cases h
    | succ m => exact Nat.succ_pos m
  | succ j ih =>
    intro m hl h
    cases m with
    | zero => exact absurd hl (Nat.not_succ_le_zero j)
    | succ m => exact Nat.succ_lt_succ (ih m (Nat.le_of_succ_le_succ hl) h)

theorem lsum_congr (a : Nat -> Nat) (x y : Nat -> Bool) : forall m, (forall i, i < m -> x i = y i) -> lsum a x m = lsum a y m
  | 0, _ => rfl
  | m + 1, h => by
    show lsum a x m + cond (x m) (a m) 0 = lsum a y m + cond (y m) (a m) 0
    rw [lsum_congr a x y m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem beq_lt (i j : Nat) (h : i < j) : Nat.beq i j = false := by
  cases e : Nat.beq i j with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e] at h; exact absurd h (Nat.lt_irrefl j)

theorem upd_ge (a : Nat -> Nat) (z : Nat -> Bool) (j : Nat) (v : Bool) (m : Nat) (h : m ≤ j) :
    lsum a (upd z j v) m = lsum a z m :=
  lsum_congr a _ _ m (fun i hi => by
    show cond (Nat.beq i j) v (z i) = z i
    rw [beq_lt i j (Nat.lt_of_lt_of_le hi h)]; rfl)

/-- **Updating coordinate j < m flips the parity by a_j (z_j XOR v).** -/
theorem od_upd (a : Nat -> Nat) (z : Nat -> Bool) (j : Nat) (v : Bool) : forall m, j < m ->
    od (lsum a (upd z j v) m) = xor (od (lsum a z m)) (od (a j) && xor (z j) v)
  | 0, h => absurd h (Nat.not_lt_zero j)
  | m + 1, h => by
    show od (lsum a (upd z j v) m + cond (upd z j v m) (a m) 0) = xor (od (lsum a z m + cond (z m) (a m) 0)) _
    cases e : Nat.beq m j with
    | true =>
      have ej : m = j := Nat.eq_of_beq_eq_true e
      have eu : upd z j v m = v := by show cond (Nat.beq m j) v (z m) = v; rw [e]; rfl
      rw [eu, upd_ge a z j v m (Nat.le_of_eq ej), od_add, od_add, <- ej, od_cond, od_cond]
      cases v <;> cases z m <;> cases od (lsum a z m) <;> cases od (a m) <;> rfl
    | false =>
      have hj : j < m := le_ne_lt j m (Nat.le_of_lt_succ h) e
      have eu : upd z j v m = z m := by show cond (Nat.beq m j) v (z m) = z m; rw [e]; rfl
      rw [eu, od_add, od_add, od_upd a z j v m hj]
      cases od (cond (z m) (a m) 0) <;> cases od (lsum a z m) <;> cases (od (a j) && xor (z j) v) <;> rfl

/-- **Adding c times another coefficient vector adds c times its parity.** -/
theorem od_lin (a A : Nat -> Nat) (c : Nat) (z : Nat -> Bool) : forall m,
    od (lsum (fun i => a i + c * A i) z m) = xor (od (lsum a z m)) (od c && od (lsum A z m))
  | 0 => by show od 0 = xor (od 0) (od c && od 0); cases od c <;> rfl
  | m + 1 => by
    show od (lsum (fun i => a i + c * A i) z m + cond (z m) (a m + c * A m) 0) =
      xor (od (lsum a z m + cond (z m) (a m) 0)) (od c && od (lsum A z m + cond (z m) (A m) 0))
    rw [od_add, od_lin a A c z m, od_add, od_add]
    cases z m with
    | false =>
      show xor (xor (od (lsum a z m)) (od c && od (lsum A z m))) (od 0) =
        xor (xor (od (lsum a z m)) (od 0)) (od c && xor (od (lsum A z m)) (od 0))
      cases od (lsum a z m) <;> cases od c <;> cases od (lsum A z m) <;> rfl
    | true =>
      show xor (xor (od (lsum a z m)) (od c && od (lsum A z m))) (od (a m + c * A m)) =
        xor (xor (od (lsum a z m)) (od (a m))) (od c && xor (od (lsum A z m)) (od (A m)))
      rw [od_add, od_mul]
      cases od (lsum a z m) <;> cases od c <;> cases od (lsum A z m) <;> cases od (a m) <;> cases od (A m) <;> rfl

def dlt (j t : Nat) (i : Nat) : Nat := cond (Nat.beq i j) t 0

theorem lsum_delta_ge (j t : Nat) (z : Nat -> Bool) (m : Nat) (h : m ≤ j) : lsum (dlt j t) z m = 0 :=
  Found.Pnp2604.lsum_zero _ z m (fun i hi => by
    show cond (Nat.beq i j) t 0 = 0
    rw [beq_lt i j (Nat.lt_of_lt_of_le hi h)]; rfl)

/-- **A bump t at coordinate j < m adds t z_j to the parity.** -/
theorem od_delta (j t : Nat) (z : Nat -> Bool) : forall m, j < m -> od (lsum (dlt j t) z m) = (z j && od t)
  | 0, h => absurd h (Nat.not_lt_zero j)
  | m + 1, h => by
    show od (lsum (dlt j t) z m + cond (z m) (cond (Nat.beq m j) t 0) 0) = _
    cases e : Nat.beq m j with
    | true =>
      have ej : m = j := Nat.eq_of_beq_eq_true e
      rw [lsum_delta_ge j t z m (Nat.le_of_eq ej), Nat.zero_add, <- ej]
      cases z m <;> rfl
    | false =>
      have hj : j < m := le_ne_lt j m (Nat.le_of_lt_succ h) e
      show od (lsum (dlt j t) z m + cond (z m) 0 0) = _
      rw [od_add, od_delta j t z m hj]
      cases z m <;> cases z j <;> cases od t <;> rfl

theorem beq_symm : forall i n : Nat, Nat.beq i n = false -> Nat.beq n i = false := by
  intro i
  induction i with
  | zero => intro n h; cases n with | zero => cases h | succ n => rfl
  | succ i ih => intro n h; cases n with | zero => rfl | succ n => exact ih n h

theorem and_all (x : Nat -> Bool) : forall n, andB x n = true -> forall i, i < n -> x i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (andB x n && x n) = true := h
    cases e1 : andB x n with
    | false => rw [e1] at h'; cases h'
    | true =>
      rw [e1] at h'
      cases e : Nat.beq i n with
      | true => rw [Nat.eq_of_beq_eq_true e]; exact h'
      | false => exact and_all x n e1 i (le_ne_lt i n (Nat.le_of_lt_succ hi) (beq_symm i n e))

theorem all_and (x : Nat -> Bool) : forall n, (forall i, i < n -> x i = true) -> andB x n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (andB x n && x n) = true
    rw [all_and x n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

end Found.Pnp2619

#print axioms Found.Pnp2619.od_add
#print axioms Found.Pnp2619.od_succ
#print axioms Found.Pnp2619.od_mul
#print axioms Found.Pnp2619.od_cond
#print axioms Found.Pnp2619.le_ne_lt
#print axioms Found.Pnp2619.lsum_congr
#print axioms Found.Pnp2619.beq_lt
#print axioms Found.Pnp2619.upd_ge
#print axioms Found.Pnp2619.od_upd
#print axioms Found.Pnp2619.od_lin
#print axioms Found.Pnp2619.lsum_delta_ge
#print axioms Found.Pnp2619.od_delta
#print axioms Found.Pnp2619.beq_symm
#print axioms Found.Pnp2619.and_all
#print axioms Found.Pnp2619.all_and
