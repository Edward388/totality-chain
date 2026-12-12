/-
  T330 piece 658. found/Pnp658 -- the branching count with the formula in the node (route W,
  algorithmic side: one search tree for all leaves of the computation, for the graft of Pnp656).

  The nodes (F, n, p) carry the formula and the number of variables; the leaf test, values and
  children are those of Pnp655 for F and n (lfC, vSC, kidsC), and the tree values and node counts
  agree with Pnp655 (tvC_eq, ndC_eq). The roots rP n R f and rQ n R f start the searches of the
  positive and negative parts of Pnp657; from fuel n + 2 on their values are cntP n R f and
  cntQ n R f (rootP_val, rootQ_val).
    * SN, lfC, vSC, kidsC, rho0, rP, rQ;
    * tvC_eq, ndC_eq, root_val, zero_val, rootP_val, rootQ_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp657
import found.Pnp655

namespace Found.Pnp658

open Found.RootComp (CNF)
open Found.Pnp335 (count)
open Found.Pnp337 (negD)
open Found.Pnp383 (LC)
open Found.Pnp521 (nrmF)
open Found.Pnp607 (Asg)
open Found.Pnp635 (tvL tv nd)
open Found.Pnp655 (lfS vS kidsS tvS_count)
open Found.Pnp656 (tvL_map allL_all)
open Found.Pnp657 (cntP cntQ)

/-- Search nodes carrying the formula and the number of variables. -/
abbrev SN : Type := CNF × (Nat × (Nat × Asg))

def lfC (z : SN) : Bool := lfS z.1 z.2.2
def vSC (z : SN) : Nat := vS z.1 z.2.1 z.2.2
def kidsC (z : SN) : List SN := (kidsS z.1 z.2.2).map (fun q => (z.1, (z.2.1, q)))

theorem tvC_eq : forall (j : Nat) (F : CNF) (n : Nat) (p : Nat × Asg),
    tv lfC vSC kidsC j (F, (n, p)) = tv (lfS F) (vS F n) (kidsS F) j p
  | 0, _, _, _ => rfl
  | j + 1, F, n, p => by
    show (match lfS F p with
      | true => vS F n p
      | false => tvL (tv lfC vSC kidsC j) ((kidsS F p).map (fun q => (F, (n, q))))) =
      (match lfS F p with | true => vS F n p | false => tvL (tv (lfS F) (vS F n) (kidsS F) j) (kidsS F p))
    cases lfS F p with
    | true => rfl
    | false =>
      show tvL (tv lfC vSC kidsC j) ((kidsS F p).map (fun q => (F, (n, q)))) = tvL (tv (lfS F) (vS F n) (kidsS F) j) (kidsS F p)
      rw [tvL_map]
      exact Found.Pnp636.tvL_congr _ _ (kidsS F p) (allL_all _ (fun q => tvC_eq j F n q) (kidsS F p))

theorem ndC_eq : forall (j : Nat) (F : CNF) (n : Nat) (p : Nat × Asg),
    nd lfC kidsC j (F, (n, p)) = nd (lfS F) (kidsS F) j p
  | 0, _, _, _ => rfl
  | j + 1, F, n, p => by
    show (match lfS F p with
      | true => 1
      | false => 1 + tvL (nd lfC kidsC j) ((kidsS F p).map (fun q => (F, (n, q))))) =
      (match lfS F p with | true => 1 | false => 1 + tvL (nd (lfS F) (kidsS F) j) (kidsS F p))
    cases lfS F p with
    | true => rfl
    | false =>
      show 1 + tvL (nd lfC kidsC j) ((kidsS F p).map (fun q => (F, (n, q)))) = 1 + tvL (nd (lfS F) (kidsS F) j) (kidsS F p)
      rw [tvL_map, Found.Pnp636.tvL_congr _ _ (kidsS F p) (allL_all _ (fun q => ndC_eq j F n q) (kidsS F p))]

def rho0 : Asg := fun _ => none

/-- The root of the positive search. -/
def rP (n : Nat) (R : CNF) : LC -> SN
  | .cnf C => (nrmF (R ++ C), (n, (n + 1, rho0)))
  | .dnf _ => (nrmF R, (n, (n + 1, rho0)))
  | .orL _ => ([], (0, (0, rho0)))
  | .andL _ => ([], (0, (0, rho0)))

/-- The root of the negative search. -/
def rQ (n : Nat) (R : CNF) : LC -> SN
  | .cnf _ => ([], (0, (0, rho0)))
  | .dnf D => (nrmF (R ++ negD D), (n, (n + 1, rho0)))
  | .orL _ => ([], (0, (0, rho0)))
  | .andL _ => ([], (0, (0, rho0)))

theorem root_val (F : CNF) (n j : Nat) (h : n + 2 <= j) :
    tv lfC vSC kidsC j (F, (n, (n + 1, rho0))) = count F n (n + 1) rho0 := by
  rw [tvC_eq]
  exact tvS_count F n (n + 1) rho0 j h

theorem zero_val (j : Nat) (h : 1 <= j) : tv lfC vSC kidsC j ([], (0, (0, rho0))) = 0 := by
  cases j with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ j => rfl

theorem rootP_val (n : Nat) (R : CNF) (f : LC) (j : Nat) (h : n + 2 <= j) :
    tv lfC vSC kidsC j (rP n R f) = cntP n R f := by
  have h1 : 1 <= j := Nat.le_trans (Nat.le_add_left 1 (n + 1)) h
  cases f with
  | cnf C => exact root_val _ n j h
  | dnf _ => exact root_val _ n j h
  | orL _ => exact zero_val j h1
  | andL _ => exact zero_val j h1

theorem rootQ_val (n : Nat) (R : CNF) (f : LC) (j : Nat) (h : n + 2 <= j) :
    tv lfC vSC kidsC j (rQ n R f) = cntQ n R f := by
  have h1 : 1 <= j := Nat.le_trans (Nat.le_add_left 1 (n + 1)) h
  cases f with
  | cnf _ => exact zero_val j h1
  | dnf _ => exact root_val _ n j h
  | orL _ => exact zero_val j h1
  | andL _ => exact zero_val j h1

end Found.Pnp658

#print axioms Found.Pnp658.tvC_eq
#print axioms Found.Pnp658.ndC_eq
#print axioms Found.Pnp658.root_val
#print axioms Found.Pnp658.zero_val
#print axioms Found.Pnp658.rootP_val
#print axioms Found.Pnp658.rootQ_val
