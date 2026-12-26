/-
  T330 piece 2786. found/Pnp2786 -- W53s attack (b5), step b5-1: identifying inputs keeps the separation property.
  Let p map the n inputs onto groups 0..m-1 (p i < m for i < n, every group hit). Pull a gate back by summing the
  coefficients of each group: pc a p n j = sum over i < n with p i = j of a i. Then the linear form of the pulled gate
  at y equals the linear form of the gate at y o p (lsum_pc), so gate counts agree (cnt_pull), AND on m inputs at y
  equals AND on n inputs at y o p, and a separating list on n inputs pulls back to a separating list on m inputs
  (sep_pull, per_pull). This is the identification step of attack (b5): grouping inputs whose coefficient sums vanish
  mod 6 removes them from every gate.
    * pc, bne, lsum0, lsum_add, lsum_pt, lsum_zero, lsum_pc, pull, cnt_pull, andB_pull, andB_pull0, sep_pull, per_pull.
  CIC dependence: none.
-/
import found.Pnp2784
namespace Found.Pnp2786
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)

/-- Group coefficient: the sum of a over the inputs i < n with p i = j. -/
def pc (a : Nat -> Nat) (p : Nat -> Nat) : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, j => pc a p n j + cond (Nat.beq (p n) j) (a n) 0

theorem lsum_add (u v : Nat -> Nat) (y : Nat -> Bool) : forall m, lsum (fun j => u j + v j) y m = lsum u y m + lsum v y m
  | 0 => rfl
  | m + 1 => by
    show lsum (fun j => u j + v j) y m + cond (y m) (u m + v m) 0 = (lsum u y m + cond (y m) (u m) 0) + (lsum v y m + cond (y m) (v m) 0)
    rw [lsum_add u v y m]
    cases y m with
    | false => rfl
    | true =>
      show lsum u y m + lsum v y m + (u m + v m) = lsum u y m + u m + (lsum v y m + v m)
      generalize lsum u y m = A
      generalize lsum v y m = B
      lib_nat

theorem bne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem lsum0 (y : Nat -> Bool) : forall m, lsum (fun _ => 0) y m = 0
  | 0 => rfl
  | m + 1 => by
    show lsum (fun _ => 0) y m + cond (y m) 0 0 = 0
    rw [lsum0 y m]
    cases y m <;> rfl

theorem lsum_zero (y : Nat -> Bool) (c j0 : Nat) : forall m, m ≤ j0 -> lsum (fun j => cond (Nat.beq j0 j) c 0) y m = 0
  | 0, _ => rfl
  | m + 1, h => by
    show lsum (fun j => cond (Nat.beq j0 j) c 0) y m + cond (y m) (cond (Nat.beq j0 m) c 0) 0 = 0
    rw [lsum_zero y c j0 m (Nat.le_of_succ_le h),
      bne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) h))]
    cases y m <;> rfl

theorem lsum_pt (y : Nat -> Bool) (c j0 : Nat) : forall m, j0 < m -> lsum (fun j => cond (Nat.beq j0 j) c 0) y m = cond (y j0) c 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    show lsum (fun j => cond (Nat.beq j0 j) c 0) y m + cond (y m) (cond (Nat.beq j0 m) c 0) 0 = cond (y j0) c 0
    cases Nat.lt_or_ge j0 m with
    | inl hl =>
      rw [lsum_pt y c j0 m hl, bne _ _ (Nat.ne_of_lt hl)]
      cases y m <;> rfl
    | inr hg =>
      have e : j0 = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [lsum_zero y c j0 m (Nat.le_of_eq e.symm), e, Found.Pnp2776.bself, Nat.zero_add]
      cases y m <;> rfl

/-- **The pulled linear form.** -/
theorem lsum_pc (a p : Nat -> Nat) (y : Nat -> Bool) (m : Nat) :
    forall n, (forall i, i < n -> p i < m) -> lsum (pc a p n) y m = lsum a (fun i => y (p i)) n
  | 0, _ => by
    show lsum (fun _ => 0) y m = 0
    exact lsum0 y m
  | n + 1, h => by
    show lsum (fun j => pc a p n j + cond (Nat.beq (p n) j) (a n) 0) y m = lsum a (fun i => y (p i)) n + cond (y (p n)) (a n) 0
    rw [lsum_add, lsum_pc a p y m n (fun i hi => h i (Nat.lt_succ_of_lt hi)), lsum_pt y (a n) (p n) m (h n (Nat.lt_succ_self n))]

def pull (p : Nat -> Nat) (n : Nat) (g : Gate) : Gate := (pc g.1 p n, g.2)

theorem cnt_pull (p : Nat -> Nat) (n m : Nat) (hp : forall i, i < n -> p i < m) (y : Nat -> Bool) :
    forall gs : List Gate, cnt m y (gs.map (pull p n)) = cnt n (fun i => y (p i)) gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum (pc g.1 p n) y m)) 1 0 + cnt m y (gs.map (pull p n)) =
      cond (g.2 (lsum g.1 (fun i => y (p i)) n)) 1 0 + cnt n (fun i => y (p i)) gs
    rw [lsum_pc g.1 p y m n hp, cnt_pull p n m hp y gs]

theorem andB_pull (p : Nat -> Nat) (n m : Nat) (hp : forall i, i < n -> p i < m) (x : Nat -> Bool)
    (hx : LibAccDagAnd.andB x m = true) : LibAccDagAnd.andB (fun i => x (p i)) n = true :=
  Found.Pnp2782.andB_congr (fun _ => true) _ n (fun i hi => (Found.Pnp2782.andB_all x m hx (p i) (hp i hi)).symm) ▸
    Found.Pnp2678.andB_one n

theorem andB_pull0 (p : Nat -> Nat) (n m : Nat) (hs : forall j, j < m -> Exists fun i => i < n /\ p i = j) (y : Nat -> Bool)
    (hy : LibAccDagAnd.andB y m = false) : LibAccDagAnd.andB (fun i => y (p i)) n = false := by
  obtain ⟨j, hj, h0⟩ := Found.Pnp2782.andB_ex y m hy
  obtain ⟨i, hi, e⟩ := hs j hj
  exact Found.Pnp2683.andB_zero _ n i hi (by show y (p i) = false; rw [e]; exact h0)

/-- **Identifying inputs keeps the separation property.** -/
theorem sep_pull (p : Nat -> Nat) (n m : Nat) (hp : forall i, i < n -> p i < m)
    (hs : forall j, j < m -> Exists fun i => i < n /\ p i = j) (gs : List Gate) (h : Sep n gs) :
    Sep m (gs.map (pull p n)) := by
  intro x y hx hy he
  rw [cnt_pull p n m hp x, cnt_pull p n m hp y] at he
  exact h _ _ (andB_pull p n m hp x hx) (andB_pull0 p n m hs y hy) he

theorem per_pull (p : Nat -> Nat) (n : Nat) : forall gs : List Gate, Per gs -> Per (gs.map (pull p n))
  | [], _ => fun _ h => nomatch h
  | g :: gs, h => fun g' hg' => by
    cases hg' with
    | head => exact h g (.head _)
    | tail _ h' => exact per_pull p n gs (fun g'' hg'' => h g'' (.tail _ hg'')) g' h'

end Found.Pnp2786

#print axioms Found.Pnp2786.lsum_add
#print axioms Found.Pnp2786.bne
#print axioms Found.Pnp2786.lsum0
#print axioms Found.Pnp2786.lsum_zero
#print axioms Found.Pnp2786.lsum_pt
#print axioms Found.Pnp2786.lsum_pc
#print axioms Found.Pnp2786.cnt_pull
#print axioms Found.Pnp2786.andB_pull
#print axioms Found.Pnp2786.andB_pull0
#print axioms Found.Pnp2786.sep_pull
#print axioms Found.Pnp2786.per_pull
