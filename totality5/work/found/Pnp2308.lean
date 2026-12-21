/-
  T330 piece 2308. found/Pnp2308 -- the sorted groups of a record are well formed (cell 3, (S1')).

  For a table F r l of event lists (register r, level l), regsG F B 0 R lists the nonempty groups ((r, l), F r l)
  for r < R and l < B in lexicographic order (levsG, keepC). Keys strictly increase, so neighbouring groups have
  different keys and the list is well formed for the one-pass neighbour check (regs_wf). The one-pass check of
  these groups is the conjunction of all level checks (allG_regs): the Bool conjunction allRg over r < R and l < B,
  which holds exactly when every level check holds (allLv_iff, allRg_iff).
    * ltK, ltO, ltK_ne, keepC, levsG, regsG, Good, keep_good, levs_good, regs_good, regs_wf, allLv, allRg, allG_keep,
      allG_levs, allG_regs, allLv_iff, allRg_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2306

namespace Found.Pnp2308

set_option autoImplicit false

open Found.Pnp2300 (beq_eq)
open Found.Pnp2303 (and_true_iff)
open Found.Pnp2305 (Ev chkE)
open Found.Pnp2306 (kbeq allG nonE neqK wfB)

/-- Lexicographic order on keys. -/
def ltK (a b : Nat × Nat) : Prop := a.1 < b.1 \/ (a.1 = b.1 /\ a.2 < b.2)

def ltO : Option (Nat × Nat) -> Nat × Nat -> Prop
  | none, _ => True
  | some a, b => ltK a b

theorem ltK_ne (a b : Nat × Nat) (h : ltK a b) : neqK (some a) b = true := by
  show (!(Nat.beq a.1 b.1 && Nat.beq a.2 b.2)) = true
  cases h1 : Nat.beq a.1 b.1 with
  | false => rfl
  | true =>
    cases h2 : Nat.beq a.2 b.2 with
    | false => rfl
    | true =>
      have e1 := beq_eq _ _ h1
      have e2 := beq_eq _ _ h2
      cases h with
      | inl h => rw [e1] at h; exact absurd h (Nat.lt_irrefl _)
      | inr h => rw [e2] at h; exact absurd h.2 (Nat.lt_irrefl _)

def keepC (k : Nat × Nat) : List Ev -> List ((Nat × Nat) × List Ev) -> List ((Nat × Nat) × List Ev)
  | [], xs => xs
  | e :: es, xs => (k, e :: es) :: xs

def levsG (F : Nat -> Nat -> List Ev) (r : Nat) : Nat -> Nat -> List ((Nat × Nat) × List Ev) ->
    List ((Nat × Nat) × List Ev)
  | _, 0, rest => rest
  | l, m + 1, rest => keepC (r, l) (F r l) (levsG F r (l + 1) m rest)

def regsG (F : Nat -> Nat -> List Ev) (B : Nat) : Nat -> Nat -> List ((Nat × Nat) × List Ev)
  | _, 0 => []
  | r, n + 1 => levsG F r 0 B (regsG F B (r + 1) n)

/-- Well formed after any key below k. -/
def Good (gs : List ((Nat × Nat) × List Ev)) (k : Nat × Nat) : Prop := forall p, ltO p k -> wfB p gs = true

theorem lt_next_l (p : Option (Nat × Nat)) (r l : Nat) (h : ltO p (r, l)) : ltO p (r, l + 1) := by
  cases p with
  | none => trivial
  | some a =>
    cases h with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (And.intro h.1 (Nat.lt_trans h.2 (Nat.lt_succ_self l)))

theorem lt_next_r (p : Option (Nat × Nat)) (r l : Nat) (h : ltO p (r, l)) : ltO p (r + 1, 0) := by
  cases p with
  | none => trivial
  | some a =>
    cases h with
    | inl h => exact Or.inl (Nat.lt_trans h (Nat.lt_succ_self r))
    | inr h =>
      have e : a.1 = r := h.1
      exact Or.inl (by show a.1 < r + 1; rw [e]; exact Nat.lt_succ_self r)

theorem keep_good (k k' : Nat × Nat) (hk : ltK k k') (es : List Ev) (xs : List ((Nat × Nat) × List Ev))
    (hx : Good xs k') (hmono : forall p, ltO p k -> ltO p k') : Good (keepC k es xs) k := by
  intro p hp
  cases es with
  | nil => exact hx p (hmono p hp)
  | cons e es =>
    show (nonE (e :: es) && neqK p k && wfB (some k) xs) = true
    have hn : neqK p k = true := by
      cases p with
      | none => rfl
      | some a => exact ltK_ne a k hp
    rw [hn, hx (some k) hk]
    rfl

theorem levs_good (F : Nat -> Nat -> List Ev) (r : Nat) (rest : List ((Nat × Nat) × List Ev))
    (hr : Good rest (r + 1, 0)) : forall m l, Good (levsG F r l m rest) (r, l)
  | 0, l => fun p hp => hr p (lt_next_r p r l hp)
  | m + 1, l => keep_good (r, l) (r, l + 1) (Or.inr (And.intro rfl (Nat.lt_succ_self l))) (F r l) _
      (levs_good F r rest hr m (l + 1)) (fun p hp => lt_next_l p r l hp)

theorem regs_good (F : Nat -> Nat -> List Ev) (B : Nat) : forall n r, Good (regsG F B r n) (r, 0)
  | 0, _ => fun _ _ => rfl
  | n + 1, r => levs_good F r _ (regs_good F B n (r + 1)) B 0

theorem regs_wf (F : Nat -> Nat -> List Ev) (B R : Nat) : wfB none (regsG F B 0 R) = true :=
  regs_good F B R 0 none trivial

def allLv (ini : Nat × Nat -> Option Bool) (F : Nat -> Nat -> List Ev) (r : Nat) : Nat -> Nat -> Bool
  | _, 0 => true
  | l, m + 1 => chkE (ini (r, l)) (F r l) && allLv ini F r (l + 1) m

def allRg (ini : Nat × Nat -> Option Bool) (F : Nat -> Nat -> List Ev) (B : Nat) : Nat -> Nat -> Bool
  | _, 0 => true
  | r, n + 1 => allLv ini F r 0 B && allRg ini F B (r + 1) n

theorem allG_keep (ini : Nat × Nat -> Option Bool) (k : Nat × Nat) (es : List Ev) (xs : List ((Nat × Nat) × List Ev)) :
    allG ini (keepC k es xs) = (chkE (ini k) es && allG ini xs) := by
  cases es with
  | nil => rfl
  | cons e es => rfl

theorem band_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a with
  | true => rfl
  | false => rfl

theorem allG_levs (ini : Nat × Nat -> Option Bool) (F : Nat -> Nat -> List Ev) (r : Nat)
    (rest : List ((Nat × Nat) × List Ev)) : forall m l, allG ini (levsG F r l m rest) = (allLv ini F r l m && allG ini rest)
  | 0, _ => rfl
  | m + 1, l => by
    show allG ini (keepC (r, l) (F r l) (levsG F r (l + 1) m rest)) =
      ((chkE (ini (r, l)) (F r l) && allLv ini F r (l + 1) m) && allG ini rest)
    rw [allG_keep, allG_levs ini F r rest m (l + 1), band_assoc]

theorem allG_regs (ini : Nat × Nat -> Option Bool) (F : Nat -> Nat -> List Ev) (B : Nat) :
    forall n r, allG ini (regsG F B r n) = allRg ini F B r n
  | 0, _ => rfl
  | n + 1, r => by
    show allG ini (levsG F r 0 B (regsG F B (r + 1) n)) = (allLv ini F r 0 B && allRg ini F B (r + 1) n)
    rw [allG_levs, allG_regs ini F B n (r + 1)]

theorem allLv_iff (ini : Nat × Nat -> Option Bool) (F : Nat -> Nat -> List Ev) (r : Nat) : forall m l,
    Iff (allLv ini F r l m = true) (forall i, i < m -> chkE (ini (r, l + i)) (F r (l + i)) = true)
  | 0, _ => Iff.intro (fun _ _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ => rfl)
  | m + 1, l => by
    have ih := allLv_iff ini F r m (l + 1)
    refine Iff.intro (fun h i hi => ?_) (fun h => ?_)
    · have ⟨h1, h2⟩ := (and_true_iff _ _).mp h
      cases i with
      | zero => exact h1
      | succ i =>
        have e : l + (i + 1) = (l + 1) + i := (Nat.succ_add l i).symm
        rw [e]
        exact ih.mp h2 i (Nat.lt_of_succ_lt_succ hi)
    · refine (and_true_iff _ _).mpr (And.intro (h 0 (Nat.succ_pos m)) (ih.mpr (fun i hi => ?_)))
      have e : l + (i + 1) = (l + 1) + i := (Nat.succ_add l i).symm
      have h' := h (i + 1) (Nat.succ_lt_succ hi)
      rw [e] at h'
      exact h'

theorem allRg_iff (ini : Nat × Nat -> Option Bool) (F : Nat -> Nat -> List Ev) (B : Nat) : forall n r,
    Iff (allRg ini F B r n = true)
      (forall j l, j < n -> l < B -> chkE (ini (r + j, l)) (F (r + j) l) = true)
  | 0, _ => Iff.intro (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ => rfl)
  | n + 1, r => by
    have ih := allRg_iff ini F B n (r + 1)
    refine Iff.intro (fun h j l hj hl => ?_) (fun h => ?_)
    · have ⟨h1, h2⟩ := (and_true_iff _ _).mp h
      cases j with
      | zero =>
        have h' := (allLv_iff ini F r B 0).mp h1 l hl
        rw [Nat.zero_add] at h'
        exact h'
      | succ j =>
        have e : r + (j + 1) = (r + 1) + j := (Nat.succ_add r j).symm
        rw [e]
        exact ih.mp h2 j l (Nat.lt_of_succ_lt_succ hj) hl
    · refine (and_true_iff _ _).mpr (And.intro ((allLv_iff ini F r B 0).mpr (fun i hi => ?_)) (ih.mpr (fun j l hj hl => ?_)))
      · have h' := h 0 (0 + i) (Nat.succ_pos n) (by rw [Nat.zero_add]; exact hi)
        exact h'
      · have e : r + (j + 1) = (r + 1) + j := (Nat.succ_add r j).symm
        have h' := h (j + 1) l (Nat.succ_lt_succ hj) hl
        rw [e] at h'
        exact h'

end Found.Pnp2308
#print axioms Found.Pnp2308.ltK
#print axioms Found.Pnp2308.ltO
#print axioms Found.Pnp2308.ltK_ne
#print axioms Found.Pnp2308.keepC
#print axioms Found.Pnp2308.levsG
#print axioms Found.Pnp2308.regsG
#print axioms Found.Pnp2308.Good
#print axioms Found.Pnp2308.lt_next_l
#print axioms Found.Pnp2308.lt_next_r
#print axioms Found.Pnp2308.keep_good
#print axioms Found.Pnp2308.levs_good
#print axioms Found.Pnp2308.regs_good
#print axioms Found.Pnp2308.regs_wf
#print axioms Found.Pnp2308.allLv
#print axioms Found.Pnp2308.allRg
#print axioms Found.Pnp2308.allG_keep
#print axioms Found.Pnp2308.band_assoc
#print axioms Found.Pnp2308.allG_levs
#print axioms Found.Pnp2308.allG_regs
#print axioms Found.Pnp2308.allLv_iff
#print axioms Found.Pnp2308.allRg_iff
