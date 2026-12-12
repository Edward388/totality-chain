/-
  T330 piece 635. found/Pnp635 -- a stack loop for any tree with fuel (route W, algorithmic side:
  the outer tree of the counting algorithm in the form of Pnp607, for any node type).

  A tree is given by a leaf test lf, a leaf value v and the children kids of a node. With fuel m
  the value tv m x is v x at a leaf and the sum over the children with fuel m - 1 otherwise, nd m x
  its number of nodes, lvG m x its number of leaves. The loop pops an entry (m, x): with fuel 0 it
  drops it, at a leaf it adds v x, otherwise it pushes the children with fuel m - 1. From
  (a, (m, x) :: S) the loop reaches (a + tv m x, S) after nd m x steps (iter_nd), and when every
  inner node has a child the nodes are at most (m + 1) times the leaves (nd_le).
    * mapF, tvL, tv, nd, lvG, stepG, iterG;
    * iter_add, add_assoc', mapF_app, iter_kids, iter_nd, lv_pos, sum_mul, nd_le, run_tree.
  Written with ASCII forms only. CIC dependence: none.
-/
import lib.Semi

namespace Found.Pnp635

section
variable {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α)

def mapF (m : Nat) : List α -> List (Nat × α)
  | [] => []
  | y :: ys => (m, y) :: mapF m ys

def tvL (c : α -> Nat) : List α -> Nat
  | [] => 0
  | y :: ys => c y + tvL c ys

def tv : Nat -> α -> Nat
  | 0, _ => 0
  | m + 1, x => match lf x with
    | true => v x
    | false => tvL (tv m) (kids x)

def nd : Nat -> α -> Nat
  | 0, _ => 1
  | m + 1, x => match lf x with
    | true => 1
    | false => 1 + tvL (nd m) (kids x)

def lvG : Nat -> α -> Nat
  | 0, _ => 1
  | m + 1, x => match lf x with
    | true => 1
    | false => tvL (lvG m) (kids x)

def stepG (a : Nat) : List (Nat × α) -> Nat × List (Nat × α)
  | [] => (a, [])
  | (0, _) :: S => (a, S)
  | (m + 1, x) :: S => match lf x with
    | true => (a + v x, S)
    | false => (a, mapF m (kids x) ++ S)

def iterG : Nat -> Nat × List (Nat × α) -> Nat × List (Nat × α)
  | 0, p => p
  | j + 1, p => stepG lf v kids (iterG j p).1 (iterG j p).2
end

theorem iter_add {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (m : Nat) (p : Nat × List (Nat × α)) :
    forall j : Nat, iterG lf v kids (m + j) p = iterG lf v kids j (iterG lf v kids m p)
  | 0 => rfl
  | j + 1 => by
    show stepG lf v kids (iterG lf v kids (m + j) p).1 (iterG lf v kids (m + j) p).2 =
      stepG lf v kids (iterG lf v kids j (iterG lf v kids m p)).1 (iterG lf v kids j (iterG lf v kids m p)).2
    rw [iter_add lf v kids m p j]

theorem add_assoc' (a x : Nat) : forall y : Nat, a + x + y = a + (x + y)
  | 0 => rfl
  | y + 1 => congrArg Nat.succ (add_assoc' a x y)

theorem iter_kids {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (m : Nat)
    (ih : forall (x : α) (a : Nat) (S : List (Nat × α)), iterG lf v kids (nd lf kids m x) (a, (m, x) :: S) = (a + tv lf v kids m x, S)) :
    forall (ys : List α) (a : Nat) (S : List (Nat × α)),
      iterG lf v kids (tvL (nd lf kids m) ys) (a, mapF m ys ++ S) = (a + tvL (tv lf v kids m) ys, S)
  | [], _, _ => rfl
  | y :: ys, a, S => by
    show iterG lf v kids (nd lf kids m y + tvL (nd lf kids m) ys) (a, (m, y) :: (mapF m ys ++ S)) =
      (a + (tv lf v kids m y + tvL (tv lf v kids m) ys), S)
    rw [iter_add, ih, iter_kids lf v kids m ih ys, add_assoc']

theorem iter_nd {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) :
    forall (m : Nat) (x : α) (a : Nat) (S : List (Nat × α)),
      iterG lf v kids (nd lf kids m x) (a, (m, x) :: S) = (a + tv lf v kids m x, S)
  | 0, _, _, _ => rfl
  | m + 1, x, a, S => by
    cases e : lf x with
    | true =>
      show iterG lf v kids (match lf x with | true => 1 | false => 1 + tvL (nd lf kids m) (kids x)) (a, (m + 1, x) :: S) =
        (a + (match lf x with | true => v x | false => tvL (tv lf v kids m) (kids x)), S)
      rw [e]
      show (match lf x with | true => (a + v x, S) | false => (a, mapF m (kids x) ++ S)) = _
      rw [e]
    | false =>
      show iterG lf v kids (match lf x with | true => 1 | false => 1 + tvL (nd lf kids m) (kids x)) (a, (m + 1, x) :: S) =
        (a + (match lf x with | true => v x | false => tvL (tv lf v kids m) (kids x)), S)
      rw [e]
      show iterG lf v kids (1 + tvL (nd lf kids m) (kids x)) (a, (m + 1, x) :: S) = _
      rw [iter_add]
      have h1 : iterG lf v kids 1 (a, (m + 1, x) :: S) = (a, mapF m (kids x) ++ S) := by
        show (match lf x with | true => (a + v x, S) | false => (a, mapF m (kids x) ++ S)) = _
        rw [e]
      rw [h1]
      exact iter_kids lf v kids m (iter_nd lf v kids m) (kids x) a S

/-- Every node has at least one leaf when every inner node has a child. -/
theorem lv_pos {α : Type} (lf : α -> Bool) (kids : α -> List α)
    (hk : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys) :
    forall (m : Nat) (x : α), 1 <= lvG lf kids m x
  | 0, _ => Nat.le_refl 1
  | m + 1, x => by
    show 1 <= (match lf x with | true => 1 | false => tvL (lvG lf kids m) (kids x))
    cases e : lf x with
    | true => exact Nat.le_refl 1
    | false =>
      have ⟨y, ys, ek⟩ := hk x e
      rw [ek]
      exact Nat.le_trans (lv_pos lf kids hk m y) (Nat.le_add_right _ _)

theorem am (A B P : Nat) : P * (A + B) = P * A + P * B := by lib_nat

theorem sum_mul {α : Type} (c c' : α -> Nat) (P : Nat) (h : forall y, c y <= P * c' y) :
    forall ys : List α, tvL c ys <= P * tvL c' ys
  | [] => Nat.zero_le _
  | y :: ys => by
    show c y + tvL c ys <= P * (c' y + tvL c' ys)
    rw [am]
    exact Nat.add_le_add (h y) (sum_mul c c' P h ys)

theorem e_s (m L : Nat) : (m + 1 + 1) * L = (m + 1) * L + L := by lib_nat
theorem e_o (m : Nat) : (m + 1 + 1) * 1 = m + 1 + 1 := by lib_nat

/-- The nodes are at most (m + 1) times the leaves. -/
theorem nd_le {α : Type} (lf : α -> Bool) (kids : α -> List α)
    (hk : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys) :
    forall (m : Nat) (x : α), nd lf kids m x <= (m + 1) * lvG lf kids m x
  | 0, _ => Nat.le_refl 1
  | m + 1, x => by
    show (match lf x with | true => 1 | false => 1 + tvL (nd lf kids m) (kids x)) <=
      (m + 1 + 1) * (match lf x with | true => 1 | false => tvL (lvG lf kids m) (kids x))
    cases e : lf x with
    | true =>
      show 1 <= (m + 1 + 1) * 1
      rw [e_o]
      exact Nat.le_add_left 1 _
    | false =>
      have hpos : 1 <= tvL (lvG lf kids m) (kids x) := by
        have ⟨y, ys, ek⟩ := hk x e
        rw [ek]
        exact Nat.le_trans (lv_pos lf kids hk m y) (Nat.le_add_right _ _)
      have hs := sum_mul (nd lf kids m) (lvG lf kids m) (m + 1) (nd_le lf kids hk m) (kids x)
      show 1 + tvL (nd lf kids m) (kids x) <= (m + 1 + 1) * tvL (lvG lf kids m) (kids x)
      rw [e_s, Nat.add_comm 1]
      exact Nat.add_le_add hs hpos

/-- The loop from one entry: the value after nd steps, the stack empty, nd <= (m + 1) lvG. -/
theorem run_tree {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α)
    (hk : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys) (m : Nat) (x : α) :
    iterG lf v kids (nd lf kids m x) (0, [(m, x)]) = (tv lf v kids m x, []) /\ nd lf kids m x <= (m + 1) * lvG lf kids m x := by
  refine ⟨?_, nd_le lf kids hk m x⟩
  have h := iter_nd lf v kids m x 0 []
  rw [Nat.zero_add] at h
  exact h

end Found.Pnp635

#print axioms Found.Pnp635.iter_add
#print axioms Found.Pnp635.add_assoc'
#print axioms Found.Pnp635.iter_kids
#print axioms Found.Pnp635.iter_nd
#print axioms Found.Pnp635.lv_pos
#print axioms Found.Pnp635.am
#print axioms Found.Pnp635.sum_mul
#print axioms Found.Pnp635.e_s
#print axioms Found.Pnp635.e_o
#print axioms Found.Pnp635.nd_le
#print axioms Found.Pnp635.run_tree
