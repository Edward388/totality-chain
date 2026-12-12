/-
  T330 piece 615. found/Pnp615 -- partial assignments as cell vectors (route W, algorithmic side:
  reading and writing a variable of the search state without a loop).

  A partial assignment on the variables below n is coded by n cells of two bits (cell: unset 00,
  false 10, true 11), variable v at the bits 2v, 2v + 1 (vC). Reading v takes two bits after 2v
  (rdC, with Owf37.tk and Owf37.dp) and gives rho v (rd_vC); writing b at v replaces the cell
  (wrC) and gives the code of upd rho v b (wr_vC), for every v < n. The code depends on rho only
  below n (vC_congr) and has length 2n (len_vC).
    * cell, vC, dcell, rdC, wrC;
    * dp0, tk0, dp_app, tk_app, dp_full, tk_full, len_cell, len_vC, dp_over, vC_congr, dcell_cell, rd_vC, wr_vC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp607
import found.Owf140

namespace Found.Pnp615

open Found.Pnp327 (upd upd_same upd_other beq_ne beq_gt)
open Found.Owf37 (tk dp)
open Found.Owf140 (app_assoc')
open Found.Pnp607 (Asg)

def cell : Option Bool -> List Bool
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

/-- The cells of the variables below n. -/
def vC (rho : Asg) : Nat -> List Bool
  | 0 => []
  | n + 1 => vC rho n ++ cell (rho n)

def dcell : List Bool -> Option Bool
  | [] => none
  | false :: _ => none
  | [true] => none
  | true :: false :: _ => some false
  | true :: true :: _ => some true

def rdC (x : List Bool) (v : Nat) : Option Bool := dcell (tk 2 (dp (v + v) x))

def wrC (x : List Bool) (v : Nat) (b : Bool) : List Bool := tk (v + v) x ++ (cell (some b) ++ dp (v + v + 2) x)

theorem dp0 : forall w : List Bool, dp 0 w = w
  | [] => rfl
  | _ :: _ => rfl

theorem tk0 : forall w : List Bool, tk 0 w = []
  | [] => rfl
  | _ :: _ => rfl

theorem dp_app (B : List Bool) : forall (k : Nat) (A : List Bool), k <= A.length -> dp k (A ++ B) = dp k A ++ B
  | 0, A, _ => by rw [dp0, dp0]
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: A, h => dp_app B k A (Nat.le_of_succ_le_succ h)

theorem tk_app (B : List Bool) : forall (k : Nat) (A : List Bool), k <= A.length -> tk k (A ++ B) = tk k A
  | 0, A, _ => by rw [tk0, tk0]
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, a :: A, h => congrArg (List.cons a) (tk_app B k A (Nat.le_of_succ_le_succ h))

theorem dp_full (B : List Bool) : forall A : List Bool, dp A.length (A ++ B) = B
  | [] => dp0 B
  | _ :: A => dp_full B A

theorem tk_full (B : List Bool) : forall A : List Bool, tk A.length (A ++ B) = A
  | [] => tk0 B
  | a :: A => congrArg (List.cons a) (tk_full B A)

theorem len_cell : forall o : Option Bool, (cell o).length = 2
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem len_vC (rho : Asg) : forall n : Nat, (vC rho n).length = n + n
  | 0 => rfl
  | n + 1 => by
    show (vC rho n ++ cell (rho n)).length = n + 1 + (n + 1)
    rw [Found.Owf37.len_app, len_vC rho n, len_cell]
    have e : n + n + 2 = n + 1 + (n + 1) := by lib_nat
    exact e

theorem dp_over (o : Option Bool) : forall A : List Bool, dp (A.length + 2) (A ++ cell o) = []
  | [] => by
    cases o with
    | none => rfl
    | some c => cases c with
      | false => rfl
      | true => rfl
  | _ :: A => dp_over o A

theorem vC_congr (rho rho' : Asg) : forall n : Nat, (forall w, w < n -> rho w = rho' w) -> vC rho n = vC rho' n
  | 0, _ => rfl
  | n + 1, h => by
    show vC rho n ++ cell (rho n) = vC rho' n ++ cell (rho' n)
    rw [vC_congr rho rho' n (fun w hw => h w (Nat.lt_succ_of_lt hw)), h n (Nat.lt_succ_self n)]

theorem dcell_cell : forall o : Option Bool, dcell (cell o) = o
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem tk_cell (o : Option Bool) : tk 2 (cell o) = cell o := by
  cases o with
  | none => rfl
  | some b => cases b with
    | false => rfl
    | true => rfl

theorem two_le (v n : Nat) (h : v < n) : v + v + 2 <= n + n := by
  have q : v + 1 + (v + 1) <= n + n := Nat.add_le_add h h
  rw [<- Nat.add_assoc, Nat.add_right_comm v 1 v] at q
  exact q

theorem len_dp_ge (A : List Bool) (j : Nat) (h : j + 2 <= A.length) : 2 <= (dp j A).length := by
  have ⟨r, hr⟩ := Nat.le.dest h
  have e : A.length = j + (2 + r) := by rw [← hr, Found.Pnp607.add_assoc']
  rw [Found.Owf37.len_dp j (2 + r) A e]
  exact Nat.le_add_right 2 r

theorem lt_cases (v n : Nat) (h : v < n + 1) : v < n \/ v = n := by
  cases Nat.lt_or_ge v n with
  | inl l => exact Or.inl l
  | inr g => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) g)

/-- Reading the cell of v gives rho v. -/
theorem rd_vC (rho : Asg) : forall (n v : Nat), v < n -> rdC (vC rho n) v = rho v
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, h => by
    show dcell (tk 2 (dp (v + v) (vC rho n ++ cell (rho n)))) = rho v
    cases lt_cases v n h with
    | inl l =>
      have hl : v + v + 2 <= (vC rho n).length := by rw [len_vC]; exact two_le v n l
      rw [dp_app _ (v + v) _ (Nat.le_trans (Nat.le_add_right _ 2) hl),
        tk_app _ 2 _ (len_dp_ge _ _ hl)]
      exact rd_vC rho n v l
    | inr e =>
      rw [e]
      have hl : n + n = (vC rho n).length := (len_vC rho n).symm
      rw [hl, dp_full, tk_cell, dcell_cell]

/-- Writing b at v gives the cells of upd rho v b. -/
theorem wr_vC (rho : Asg) (b : Bool) : forall (n v : Nat), v < n -> vC (upd rho v b) n = wrC (vC rho n) v b
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, h => by
    show vC (upd rho v b) n ++ cell (upd rho v b n) =
      tk (v + v) (vC rho n ++ cell (rho n)) ++ (cell (some b) ++ dp (v + v + 2) (vC rho n ++ cell (rho n)))
    cases lt_cases v n h with
    | inl l =>
      have hl : v + v + 2 <= (vC rho n).length := by rw [len_vC]; exact two_le v n l
      rw [upd_other rho v n b (beq_gt n v l), wr_vC rho b n v l,
        tk_app _ (v + v) _ (Nat.le_trans (Nat.le_add_right _ 2) hl), dp_app _ (v + v + 2) _ hl]
      show (tk (v + v) (vC rho n) ++ (cell (some b) ++ dp (v + v + 2) (vC rho n))) ++ cell (rho n) =
        tk (v + v) (vC rho n) ++ (cell (some b) ++ (dp (v + v + 2) (vC rho n) ++ cell (rho n)))
      rw [app_assoc', app_assoc']
    | inr e =>
      rw [e, upd_same]
      have hc : vC (upd rho n b) n = vC rho n :=
        vC_congr _ _ n (fun w hw => upd_other rho n w b (beq_ne w n hw))
      rw [hc]
      have hl : n + n = (vC rho n).length := (len_vC rho n).symm
      rw [hl, tk_full]
      have e3 : dp ((vC rho n).length + 2) (vC rho n ++ cell (rho n)) = [] := dp_over (rho n) (vC rho n)
      rw [e3, Found.Owf125.app_nil']

end Found.Pnp615

#print axioms Found.Pnp615.dp0
#print axioms Found.Pnp615.tk0
#print axioms Found.Pnp615.dp_app
#print axioms Found.Pnp615.tk_app
#print axioms Found.Pnp615.dp_full
#print axioms Found.Pnp615.tk_full
#print axioms Found.Pnp615.len_cell
#print axioms Found.Pnp615.len_vC
#print axioms Found.Pnp615.dp_over
#print axioms Found.Pnp615.vC_congr
#print axioms Found.Pnp615.dcell_cell
#print axioms Found.Pnp615.tk_cell
#print axioms Found.Pnp615.two_le
#print axioms Found.Pnp615.len_dp_ge
#print axioms Found.Pnp615.lt_cases
#print axioms Found.Pnp615.rd_vC
#print axioms Found.Pnp615.wr_vC
