/-
  T330 piece 406. found/Pnp406 -- reading the head cells of all tapes (direction TM -> RM of
  P_RM = P_TM).

  readT k i f pops the head cell (c + 1 bits) off the right stack register rR j of each tape
  j = i .. i + k - 1 (an empty register gives the blank cell zs (c + 1) and stays empty) and goes
  on with f of the cells read. Proved (read_sem): it ends in f (symL Rs i k) with every rR j in the
  range holding flat (tail (Rs j)), every other register unchanged, in at most c + 1 steps per
  tape. The cell read is the symbol the stack machine reads (topSym_read).
    * topSym, symL, readT, PostR, read_shift, read_nthd, zs_read, topSym_read, read_sem.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp405

namespace Found.Pnp406

open Found.Pnp1 (read)
open Found.Pnp7 (nthd)
open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp388 (zs)
open Found.Pnp400 (topC tailC beq_lt)
open Found.Pnp402 (PT tgT rgT stT)
open Found.Pnp403 (rd rd_sem rd_empty)
open Found.Pnp404 (flat AllLen beq_symm)
open Found.Pnp405 (rR rRR)

/-- The cell on top of a right stack, blank if there is none. -/
def topSym (n : Nat) : List (List Bool) -> List Bool
  | [] => zs n
  | c :: _ => c

def symL (n : Nat) (Rs : Nat -> List (List Bool)) : Nat -> Nat -> List (List Bool)
  | _, 0 => []
  | i, k + 1 => topSym n (Rs i) :: symL n Rs (i + 1) k

/-- Read the head cells of the tapes i .. i + k - 1, then f of them. -/
def readT (c : Nat) : Nat -> Nat -> (List (List Bool) -> PT) -> PT
  | 0, _, f => f []
  | k + 1, i, f => rd (rR i) (readT c k (i + 1) (fun ss => f (zs (c + 1) :: ss))) (c + 1)
      (fun cell => readT c k (i + 1) (fun ss => f (cell :: ss)))

def PostR (Rs : Nat -> List (List Bool)) (i k : Nat) (x y : Nat -> List Bool) : Prop :=
  (forall j, i <= j -> j < i + k -> y (rR j) = flat (tailC (Rs j))) /\
  (forall r, (forall j, i <= j -> j < i + k -> Nat.beq r (rR j) = false) -> y r = x r)

theorem read_shift (f : Nat -> Bool) : forall (n k : Nat), read f (k + 1) n = read (fun b => f (b + 1)) k n
  | 0, _ => rfl
  | n + 1, k => by
    show f (k + 1) :: read f (k + 1 + 1) n = f (k + 1) :: read (fun b => f (b + 1)) (k + 1) n
    rw [read_shift f n (k + 1)]

theorem read_nthd : forall (c : List Bool) (n : Nat), c.length = n -> read (fun b => nthd c b) 0 n = c
  | [], 0, _ => rfl
  | [], _ + 1, h => nomatch h
  | _ :: _, 0, h => nomatch h
  | a :: c, n + 1, h => by
    show a :: read (fun b => nthd (a :: c) b) (0 + 1) n = a :: c
    rw [read_shift]
    exact congrArg (List.cons a) (read_nthd c n (Nat.succ.inj h))

theorem zs_read : forall n : Nat, read (fun b => nthd [] b) 0 n = zs n
  | 0 => rfl
  | n + 1 => by
    show false :: read (fun b => nthd [] b) (0 + 1) n = false :: zs n
    rw [read_shift]
    exact congrArg (List.cons false) (zs_read n)

/-- The symbol the stack machine reads is the cell readT reads. -/
theorem topSym_read (n : Nat) (R : List (List Bool)) (hw : AllLen n R) :
    read (fun b => nthd (topC R) b) 0 n = topSym n R := by
  cases R with
  | nil => exact zs_read n
  | cons c R => exact read_nthd c n hw.1

theorem read_sem (c : Nat) (Rs : Nat -> List (List Bool)) :
    forall (k i : Nat) (f : List (List Bool) -> PT) (x : Nat -> List Bool),
    (forall j, i <= j -> j < i + k -> AllLen (c + 1) (Rs j) /\ x (rR j) = flat (Rs j)) ->
    Exists fun y => PostR Rs i k x y /\ tgT (readT c k i f) x = tgT (f (symL (c + 1) Rs i k)) y /\
      (forall r, rgT (readT c k i f) x r = rgT (f (symL (c + 1) Rs i k)) y r) /\
      stT (readT c k i f) x <= stT (f (symL (c + 1) Rs i k)) y + (c + 1) * k
  | 0, i, f, x, _ => ⟨x, ⟨fun j h1 h2 => False.elim (Nat.lt_irrefl j (Nat.lt_of_lt_of_le h2 h1)), fun _ _ => rfl⟩,
      rfl, fun _ => rfl, Nat.le_add_right _ _⟩
  | k + 1, i, f, x, h => by
    have ⟨hw, hx⟩ := h i (Nat.le_refl i) (Nat.lt_succ_of_le (Nat.le_add_right i k))
    have hrest : forall (x' : Nat -> List Bool), (forall j, i + 1 <= j -> x' (rR j) = x (rR j)) ->
        forall j, i + 1 <= j -> j < i + 1 + k -> AllLen (c + 1) (Rs j) /\ x' (rR j) = flat (Rs j) := by
      intro x' hx' j hj1 hj2
      have hj2' : j < i + (k + 1) := by
        rw [Nat.add_right_comm i 1 k] at hj2
        exact hj2
      have ⟨b1, b2⟩ := h j (Nat.le_trans (Nat.le_succ i) hj1) hj2'
      exact ⟨b1, (hx' j hj1).trans b2⟩
    have hlt : forall j, i + 1 <= j -> Nat.beq (rR j) (rR i) = false :=
      fun j hj => rRR j i (beq_symm _ _ (beq_lt i j hj))
    cases hR : Rs i with
    | nil =>
      have hx0 : x (rR i) = [] := by rw [hx, hR]; rfl
      have ⟨d1, d2, d3⟩ := rd_empty (rR i) (readT c k (i + 1) (fun ss => f (zs (c + 1) :: ss))) c
        (fun cell => readT c k (i + 1) (fun ss => f (cell :: ss))) x hx0
      have ⟨y, ⟨p1, p2⟩, q1, q2, q3⟩ := read_sem c Rs k (i + 1) (fun ss => f (zs (c + 1) :: ss)) x
        (hrest x (fun _ _ => rfl))
      refine ⟨y, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        cases Nat.lt_or_ge i j with
        | inl hij =>
          have hj2' : j < i + 1 + k := by
            rw [Nat.add_right_comm i 1 k]
            exact hj2
          exact p1 j hij hj2'
        | inr hji =>
          have ej : j = i := Nat.le_antisymm hji hj1
          subst ej
          rw [p2 (rR j) (fun j' hj' _ => rRR j j' (beq_lt j j' hj')), hx0, hR]
          rfl
      · intro r hr
        exact p2 r (fun j' hj1 hj2 => hr j' (Nat.le_trans (Nat.le_succ i) hj1) (by
          rw [Nat.add_right_comm i 1 k] at hj2
          exact hj2))
      · show tgT (rd (rR i) _ (c + 1) _) x = _
        rw [d1, q1]
        show tgT (f (zs (c + 1) :: symL (c + 1) Rs (i + 1) k)) y = tgT (f (topSym (c + 1) (Rs i) :: symL (c + 1) Rs (i + 1) k)) y
        rw [hR]
        rfl
      · intro r
        show rgT (rd (rR i) _ (c + 1) _) x r = _
        rw [d2 r, q2 r]
        show rgT (f (zs (c + 1) :: symL (c + 1) Rs (i + 1) k)) y r = rgT (f (topSym (c + 1) (Rs i) :: symL (c + 1) Rs (i + 1) k)) y r
        rw [hR]
        rfl
      · show stT (rd (rR i) _ (c + 1) _) x <= _
        rw [d3]
        have e : stT (f (zs (c + 1) :: symL (c + 1) Rs (i + 1) k)) y =
            stT (f (topSym (c + 1) (Rs i) :: symL (c + 1) Rs (i + 1) k)) y := by rw [hR]; rfl
        rw [e] at q3
        exact Nat.le_trans (Nat.add_le_add_right q3 1) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ 1))
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le c)) _) _))
    | cons cell T =>
      have hx1 : x (rR i) = cell ++ flat T := by rw [hx, hR]; rfl
      have hcl : cell.length = c + 1 := by
        have hw' := hw
        rw [hR] at hw'
        exact hw'.1
      have ⟨d1, d2, d3⟩ := rd_sem (rR i) (readT c k (i + 1) (fun ss => f (zs (c + 1) :: ss))) (c + 1)
        (fun cell => readT c k (i + 1) (fun ss => f (cell :: ss))) x cell (flat T) hcl hx1
      have ⟨y, ⟨p1, p2⟩, q1, q2, q3⟩ := read_sem c Rs k (i + 1) (fun ss => f (cell :: ss)) (upd x (rR i) (flat T))
        (hrest _ (fun j hj => upd_other x (rR i) (rR j) _ (hlt j hj)))
      have es : topSym (c + 1) (Rs i) = cell := by rw [hR]; rfl
      refine ⟨y, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        cases Nat.lt_or_ge i j with
        | inl hij =>
          have hj2' : j < i + 1 + k := by
            rw [Nat.add_right_comm i 1 k]
            exact hj2
          exact p1 j hij hj2'
        | inr hji =>
          have ej : j = i := Nat.le_antisymm hji hj1
          subst ej
          rw [p2 (rR j) (fun j' hj' _ => rRR j j' (beq_lt j j' hj')), upd_same, hR]
          rfl
      · intro r hr
        rw [p2 r (fun j' hj1 hj2 => hr j' (Nat.le_trans (Nat.le_succ i) hj1) (by
          rw [Nat.add_right_comm i 1 k] at hj2
          exact hj2))]
        exact upd_other x (rR i) r _ (hr i (Nat.le_refl i) (Nat.lt_succ_of_le (Nat.le_add_right i k)))
      · show tgT (rd (rR i) _ (c + 1) _) x = _
        rw [d1, q1]
        show _ = tgT (f (topSym (c + 1) (Rs i) :: symL (c + 1) Rs (i + 1) k)) y
        rw [es]
      · intro r
        show rgT (rd (rR i) _ (c + 1) _) x r = _
        rw [d2 r, q2 r]
        show _ = rgT (f (topSym (c + 1) (Rs i) :: symL (c + 1) Rs (i + 1) k)) y r
        rw [es]
      · show stT (rd (rR i) _ (c + 1) _) x <= _
        rw [d3]
        have e : stT (f (cell :: symL (c + 1) Rs (i + 1) k)) y =
            stT (f (topSym (c + 1) (Rs i) :: symL (c + 1) Rs (i + 1) k)) y := by rw [es]
        rw [e] at q3
        exact Nat.le_trans (Nat.add_le_add_right q3 (c + 1)) (Nat.le_of_eq (Nat.add_assoc _ _ (c + 1)))

end Found.Pnp406

#print axioms Found.Pnp406.read_shift
#print axioms Found.Pnp406.read_nthd
#print axioms Found.Pnp406.zs_read
#print axioms Found.Pnp406.topSym_read
#print axioms Found.Pnp406.read_sem
