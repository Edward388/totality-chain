/-
  T330 piece 655. found/Pnp655 -- the branching count as a tree (route W, algorithmic side: the
  base count Pnp335.count as an instance of the tree loop of Pnp635, for the merged tree of (iv)).

  The nodes are pairs (t, rho). A node is a leaf at fuel 0, when no clause is open (value
  2^free rho n), or when the first open clause has no unset literal (value 0); otherwise its
  children are the branches Pnp607.kids over the unset literals of the first open clause (lfS, vS,
  kidsS). Every inner node has a child (kidsS_ne), and with fuel at least t + 1 the tree value is
  the count (tvS_count).
    * lfU, lfO1, vO1, kdO1, lfS, vS, kidsS;
    * kids_ne, kidsS_ne, tvL_kids, tvS_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp654
import found.Pnp607

namespace Found.Pnp655

open Found.RootComp (Lit Clause CNF)
open Found.Pnp327 (upd free uns firstOpen)
open Found.Pnp335 (cntW count)
open Found.Pnp607 (Asg kids)
open Found.Pnp635 (tvL tv)

def lfU : Clause -> Bool
  | [] => true
  | _ :: _ => false

def lfO1 (rho : Asg) : Option Clause -> Bool
  | none => true
  | some C => lfU (uns rho C)

def vO1 (n : Nat) (rho : Asg) : Option Clause -> Nat
  | none => 2 ^ free rho n
  | some _ => 0

def kdO1 (t : Nat) (rho : Asg) : Option Clause -> List (Nat × Asg)
  | none => []
  | some C => kids t rho (uns rho C)

section
variable (F : CNF) (n : Nat)

def lfS : Nat × Asg -> Bool
  | (0, _) => true
  | (_ + 1, rho) => lfO1 rho (firstOpen rho F)

def vS : Nat × Asg -> Nat
  | (0, _) => 0
  | (_ + 1, rho) => vO1 n rho (firstOpen rho F)

def kidsS : Nat × Asg -> List (Nat × Asg)
  | (0, _) => []
  | (t + 1, rho) => kdO1 t rho (firstOpen rho F)
end

theorem kids_ne (t : Nat) (rho : Asg) : forall ls : Clause, lfU ls = false ->
    Exists fun y => Exists fun ys => kids t rho ls = y :: ys
  | [], h => by cases h
  | _ :: _, _ => ⟨_, _, rfl⟩

/-- Every inner node has a child. -/
theorem kidsS_ne (F : CNF) : forall x : Nat × Asg, lfS F x = false -> Exists fun y => Exists fun ys => kidsS F x = y :: ys
  | (0, _), h => by cases h
  | (t + 1, rho), h => by
    have h' : lfO1 rho (firstOpen rho F) = false := h
    show Exists fun y => Exists fun ys => kdO1 t rho (firstOpen rho F) = y :: ys
    cases e : firstOpen rho F with
    | none => rw [e] at h'; cases h'
    | some C =>
      rw [e] at h'
      exact kids_ne t rho (uns rho C) h'

theorem tvL_kids (F : CNF) (n : Nat) (t m : Nat) (H : forall r : Asg, tv (lfS F) (vS F n) (kidsS F) m (t, r) = count F n t r) :
    forall (rho : Asg) (ls : Clause), tvL (tv (lfS F) (vS F n) (kidsS F) m) (kids t rho ls) = cntW (count F n t) rho ls
  | _, [] => rfl
  | rho, l :: ls => by
    show tv (lfS F) (vS F n) (kidsS F) m (t, upd rho l.2 l.1) + tvL (tv (lfS F) (vS F n) (kidsS F) m) (kids t (upd rho l.2 (!l.1)) ls) =
      count F n t (upd rho l.2 l.1) + cntW (count F n t) (upd rho l.2 (!l.1)) ls
    rw [H, tvL_kids F n t m H (upd rho l.2 (!l.1)) ls]

/-- With fuel at least t + 1 the tree value is the count. -/
theorem tvS_count (F : CNF) (n : Nat) : forall (t : Nat) (rho : Asg) (m : Nat), t + 1 <= m ->
    tv (lfS F) (vS F n) (kidsS F) m (t, rho) = count F n t rho
  | _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _, _ + 1, _ => rfl
  | t + 1, rho, m + 1, h => by
    show (match lfO1 rho (firstOpen rho F) with
      | true => vO1 n rho (firstOpen rho F)
      | false => tvL (tv (lfS F) (vS F n) (kidsS F) m) (kdO1 t rho (firstOpen rho F))) =
      (match firstOpen rho F with
      | none => 2 ^ free rho n
      | some C => cntW (count F n t) rho (uns rho C))
    cases e : firstOpen rho F with
    | none => rfl
    | some C =>
      show (match lfU (uns rho C) with
        | true => 0
        | false => tvL (tv (lfS F) (vS F n) (kidsS F) m) (kids t rho (uns rho C))) = cntW (count F n t) rho (uns rho C)
      cases eu : uns rho C with
      | nil => rfl
      | cons l ls =>
        show tvL (tv (lfS F) (vS F n) (kidsS F) m) (kids t rho (l :: ls)) = cntW (count F n t) rho (l :: ls)
        exact tvL_kids F n t m (fun r => tvS_count F n t r m (Nat.le_of_succ_le_succ h)) rho (l :: ls)

end Found.Pnp655

#print axioms Found.Pnp655.kids_ne
#print axioms Found.Pnp655.kidsS_ne
#print axioms Found.Pnp655.tvL_kids
#print axioms Found.Pnp655.tvS_count
