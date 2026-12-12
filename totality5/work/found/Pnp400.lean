/-
  T330 piece 400. found/Pnp400 -- one tape of the multi-tape Turing machine as two stacks of
  cells (direction TM -> RM of P_RM = P_TM, first piece).

  A tape with its head at cell h is held as L (the cells left of the head, nearest first) and R
  (the cells from the head on). The tape is read off revC L ++ R cell by cell; a missing cell is
  blank. Only the first n = w + 2 bits of a cell matter (the machine reads no more). A Turing step
  on the tape (write wr at the head, then move) becomes mvS on the stacks, with the written cell
  stored as any v agreeing with wr on the first n bits:
    * rt: (v :: L, tail R); st: (L, v :: tail R); lt: (L0, c :: v :: tail R) for L = c :: L0, and
      ([], v :: tail R) at cell 0.
  Proved: the stacks after mvS are the old cells with the head cell replaced (mv_list, cell_upd),
  the head moves as mvH (mv_head), the symbol under the head is the top of R (rd_top), and the
  representation is kept by a step (tstep).
    * revC, cellAt, topC, tailC, TRep, mvS;
    * app_assocC, len_appC, len_revC, beq_lt, beq_add_succ, lt_or_add, cellAt_app_lt,
      cellAt_app_add, mv_list, mv_head, cell_upd, read_congr, rd_top, tstep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp392

namespace Found.Pnp400

open Found.Pnp1 (read)
open Found.Pnp7 (nthd)
open Found.Pnp386 (Mv sel mvH)
open Found.Pnp388 (beq_self')
open Found.Pnp390 (selL)

def revC : List (List Bool) -> List (List Bool)
  | [] => []
  | c :: L => revC L ++ [c]

def cellAt : List (List Bool) -> Nat -> List Bool
  | [], _ => []
  | c :: _, 0 => c
  | _ :: l, j + 1 => cellAt l j

def topC : List (List Bool) -> List Bool
  | [] => []
  | c :: _ => c

def tailC : List (List Bool) -> List (List Bool)
  | [] => []
  | _ :: l => l

/-- The tape t (first n bits of each cell) with head h is held by the stacks L, R. -/
def TRep (n : Nat) (t : Nat -> Nat -> Bool) (h : Nat) (L R : List (List Bool)) : Prop :=
  h = L.length /\ forall j b, b < n -> t j b = nthd (cellAt (revC L ++ R) j) b

/-- Write the cell v at the head, then move. -/
def mvS (v : List Bool) : Mv -> List (List Bool) -> List (List Bool) -> List (List Bool) × List (List Bool)
  | .rt, L, R => (v :: L, tailC R)
  | .lt, [], R => ([], v :: tailC R)
  | .lt, c :: L, R => (L, c :: v :: tailC R)
  | .st, L, R => (L, v :: tailC R)

theorem app_assocC : forall (x y z : List (List Bool)), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | c :: x, y, z => congrArg (List.cons c) (app_assocC x y z)

theorem len_appC : forall (x y : List (List Bool)), (x ++ y).length = x.length + y.length
  | [], y => (Nat.zero_add y.length).symm
  | _ :: x, y => (congrArg Nat.succ (len_appC x y)).trans (Nat.succ_add x.length y.length).symm

theorem len_revC : forall L : List (List Bool), (revC L).length = L.length
  | [] => rfl
  | c :: L => (len_appC (revC L) [c]).trans (congrArg Nat.succ (len_revC L))

theorem beq_lt : forall j a : Nat, j < a -> Nat.beq j a = false
  | _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _ => rfl
  | j + 1, a + 1, h => beq_lt j a (Nat.lt_of_succ_lt_succ h)

theorem beq_add_succ : forall a k : Nat, Nat.beq (a + (k + 1)) a = false
  | 0, k => by
    rw [Nat.zero_add]
    rfl
  | a + 1, k => by
    show Nat.beq (Nat.succ a + (k + 1)) (Nat.succ a) = false
    rw [Nat.succ_add]
    exact beq_add_succ a k

theorem lt_or_add : forall a j : Nat, j < a \/ Exists fun k => j = a + k
  | 0, j => Or.inr ⟨j, (Nat.zero_add j).symm⟩
  | _ + 1, 0 => Or.inl (Nat.zero_lt_succ _)
  | a + 1, j + 1 =>
    match lt_or_add a j with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr ⟨k, e⟩ => Or.inr ⟨k, (congrArg Nat.succ e).trans (Nat.succ_add a k).symm⟩

theorem cellAt_app_lt : forall (A B : List (List Bool)) (j : Nat), j < A.length -> cellAt (A ++ B) j = cellAt A j
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, j + 1, h => cellAt_app_lt A B j (Nat.lt_of_succ_lt_succ h)

theorem cellAt_app_add : forall (A B : List (List Bool)) (k : Nat), cellAt (A ++ B) (A.length + k) = cellAt B k
  | [], B, k => by
    show cellAt B (0 + k) = cellAt B k
    rw [Nat.zero_add]
  | _ :: A, B, k => by
    show cellAt (_ :: (A ++ B)) (Nat.succ A.length + k) = cellAt B k
    rw [Nat.succ_add]
    exact cellAt_app_add A B k

/-- After mvS the cells are the old ones with the head cell replaced by v. -/
theorem mv_list (v : List Bool) : forall (m : Mv) (L R : List (List Bool)),
    revC (mvS v m L R).1 ++ (mvS v m L R).2 = revC L ++ v :: tailC R
  | .rt, L, R => app_assocC (revC L) [v] (tailC R)
  | .lt, [], _ => rfl
  | .lt, c :: L, R => (app_assocC (revC L) [c] (v :: tailC R)).symm
  | .st, _, _ => rfl

theorem mv_head (v : List Bool) : forall (m : Mv) (L R : List (List Bool)),
    (mvS v m L R).1.length = mvH m L.length
  | .rt, _, _ => rfl
  | .lt, [], _ => rfl
  | .lt, _ :: _, _ => rfl
  | .st, _, _ => rfl

/-- Replacing the cell at |A|. -/
theorem cell_upd (A R : List (List Bool)) (v : List Bool) (j : Nat) :
    cellAt (A ++ v :: tailC R) j = selL (Nat.beq j A.length) v (cellAt (A ++ R) j) := by
  cases lt_or_add A.length j with
  | inl h =>
    rw [cellAt_app_lt A _ j h, cellAt_app_lt A R j h, beq_lt j A.length h]
    rfl
  | inr hk =>
    have ⟨k, e⟩ := hk
    subst e
    cases k with
    | zero =>
      rw [cellAt_app_add A (v :: tailC R) 0, Nat.add_zero, beq_self' A.length]
      rfl
    | succ k =>
      rw [cellAt_app_add A (v :: tailC R) (k + 1), cellAt_app_add A R (k + 1), beq_add_succ A.length k]
      cases R with
      | nil =>
        show cellAt [] k = []
        cases k with
        | zero => rfl
        | succ _ => rfl
      | cons r T => rfl

theorem read_congr (f g : Nat -> Bool) : forall (n k : Nat), (forall i, i < n -> f (k + i) = g (k + i)) ->
    read f k n = read g k n
  | 0, _, _ => rfl
  | n + 1, k, h => by
    show f k :: read f (k + 1) n = g k :: read g (k + 1) n
    have h0 : f k = g k := h 0 (Nat.zero_lt_succ n)
    rw [h0, read_congr f g n (k + 1) (fun i hi => by
      have e : k + 1 + i = k + (i + 1) := Nat.add_right_comm k 1 i
      rw [e]
      exact h (i + 1) (Nat.succ_lt_succ hi))]

/-- The symbol under the head is the top cell of R. -/
theorem rd_top (n : Nat) (t : Nat -> Nat -> Bool) (h : Nat) (L R : List (List Bool)) (hr : TRep n t h L R) :
    read (t h) 0 n = read (fun b => nthd (topC R) b) 0 n := by
  apply read_congr (t h) _ n 0
  intro i hi
  rw [Nat.zero_add, hr.2 h i hi, hr.1]
  have e := cellAt_app_add (revC L) R 0
  rw [Nat.add_zero, len_revC] at e
  rw [e]
  cases R with
  | nil => rfl
  | cons _ _ => rfl

/-- A Turing step on one tape keeps the representation. -/
theorem tstep (n : Nat) (t : Nat -> Nat -> Bool) (h : Nat) (L R : List (List Bool)) (v wr : List Bool)
    (m : Mv) (hr : TRep n t h L R) (hv : forall b, b < n -> nthd v b = nthd wr b) :
    TRep n (fun j b => sel (Nat.beq j h) (nthd wr b) (t j b)) (mvH m h) (mvS v m L R).1 (mvS v m L R).2 := by
  refine And.intro ?_ ?_
  · rw [hr.1]
    exact (mv_head v m L R).symm
  · intro j b hb
    show sel (Nat.beq j h) (nthd wr b) (t j b) = _
    rw [mv_list v m L R, cell_upd (revC L) R v j, len_revC, ← hr.1]
    cases e : Nat.beq j h with
    | true => exact (hv b hb).symm
    | false => exact hr.2 j b hb

end Found.Pnp400

#print axioms Found.Pnp400.app_assocC
#print axioms Found.Pnp400.len_appC
#print axioms Found.Pnp400.len_revC
#print axioms Found.Pnp400.beq_lt
#print axioms Found.Pnp400.beq_add_succ
#print axioms Found.Pnp400.lt_or_add
#print axioms Found.Pnp400.cellAt_app_lt
#print axioms Found.Pnp400.cellAt_app_add
#print axioms Found.Pnp400.mv_list
#print axioms Found.Pnp400.mv_head
#print axioms Found.Pnp400.cell_upd
#print axioms Found.Pnp400.read_congr
#print axioms Found.Pnp400.rd_top
#print axioms Found.Pnp400.tstep
