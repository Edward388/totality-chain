/-
  T330 piece 328. found/Pnp328 -- the branching search for 3-CNF has at most B(n) leaves, with
  B(m+3) = B(m+2) + B(m+1) + B(m) + 1 (route W, algorithmic side).

  Let every clause of F have at most three literals, on pairwise distinct variables below n
  (Dist, VB). Then the open literals of the first open clause are at most three, unassigned and
  on distinct variables (uns_mem, uns_len, uns_dist, firstOpen_mem). Branching over j open literals
  from an assignment with f + j free variables gives at most G j f leaves, where
  G (j+1) f = B(f + j) + G j f (lvW_le: each branch fixes one more variable, free_upd), and
  G j f <= B(f + j) for j <= 3 (G_le). Hence the search from any partial assignment has at most
  B(free) leaves (lv_bound), at most B(n) from the empty assignment (lv_empty).
    * Dist, VB, OpenOK, B, G; B_pos, B_step1, B_step2, uns_mem, uns_len, uns_dist, firstOpen_mem,
      beq_of_ne, free_split, lvW_le, G_le, lv_bound, free_none, lv_empty.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp327

namespace Found.Pnp328

open Found.RootComp (Lit Clause CNF)
open Found.Pnp327 (upd isNone free clSat uns firstOpen lvW lv beq_ne beq_gt upd_other free_upd)

/-- Pairwise distinct variables. -/
def Dist : Clause -> Prop
  | [] => True
  | l :: c => (forall m, m ∈ c -> Nat.beq m.2 l.2 = false) /\ Dist c

/-- All variables below n. -/
def VB (n : Nat) (C : Clause) : Prop := forall l, l ∈ C -> l.2 < n

/-- Open literals: unassigned, below n. -/
def OpenOK (rho : Nat -> Option Bool) (n : Nat) (ls : Clause) : Prop :=
  forall l, l ∈ ls -> rho l.2 = none /\ l.2 < n

def B : Nat -> Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | m + 3 => B (m + 2) + B (m + 1) + B m + 1

def G : Nat -> Nat -> Nat
  | 0, _ => 1
  | j + 1, f => B (f + j) + G j f

theorem B_pos : forall m, 1 <= B m
  | 0 => Nat.le_refl 1
  | 1 => Nat.le_succ 1
  | 2 => Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ_of_le (Nat.le_succ 2)))
  | _ + 3 => Nat.le_add_left 1 _

theorem B_step1 : forall m, B m + 1 <= B (m + 1)
  | 0 => Nat.le_refl 2
  | 1 => Nat.le_succ 3
  | 2 => Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 5)))
  | m + 3 => by
    show B (m + 3) + 1 <= B (m + 3) + B (m + 2) + B (m + 1) + 1
    exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) 1

theorem B_step2 : forall m, B (m + 1) + B m + 1 <= B (m + 2)
  | 0 => Nat.le_refl 4
  | m + 1 => by
    show B (m + 2) + B (m + 1) + 1 <= B (m + 2) + B (m + 1) + B m + 1
    exact Nat.add_le_add_right (Nat.le_add_right _ _) 1

theorem beq_of_ne (a b : Nat) (h : a = b -> False) : Nat.beq a b = false := by
  cases Nat.lt_or_ge a b with
  | inl hl => exact beq_ne a b hl
  | inr hg => cases Nat.lt_or_ge b a with
    | inl hl => exact beq_gt a b hl
    | inr hg' => exact False.elim (h (Nat.le_antisymm hg' hg))

theorem uns_mem (rho : Nat -> Option Bool) (m : Lit) : forall C : Clause, m ∈ uns rho C -> m ∈ C /\ rho m.2 = none
  | [], h => nomatch h
  | l :: c, h => by
    cases e : rho l.2 with
    | none =>
      have t : uns rho (l :: c) = l :: uns rho c := by
        show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = l :: uns rho c
        rw [e]
      have h' : m ∈ l :: uns rho c := by
        rw [<- t]
        exact h
      cases h' with
      | head => exact And.intro (List.Mem.head _) e
      | tail _ h2 => have t := uns_mem rho m c h2; exact And.intro (List.Mem.tail _ t.1) t.2
    | some b =>
      have h' : m ∈ uns rho c := by
        have t : uns rho (l :: c) = uns rho c := by
          show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = uns rho c
          rw [e]
        rw [<- t]
        exact h
      have t := uns_mem rho m c h'
      exact And.intro (List.Mem.tail _ t.1) t.2

theorem uns_len (rho : Nat -> Option Bool) : forall C : Clause, (uns rho C).length <= C.length
  | [] => Nat.le_refl 0
  | l :: c => by
    cases e : rho l.2 with
    | none =>
      have t : uns rho (l :: c) = l :: uns rho c := by
        show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = l :: uns rho c
        rw [e]
      rw [t]
      exact Nat.succ_le_succ (uns_len rho c)
    | some b =>
      have t : uns rho (l :: c) = uns rho c := by
        show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = uns rho c
        rw [e]
      rw [t]
      exact Nat.le_succ_of_le (uns_len rho c)

theorem uns_dist (rho : Nat -> Option Bool) : forall C : Clause, Dist C -> Dist (uns rho C)
  | [], _ => True.intro
  | l :: c, h => by
    cases e : rho l.2 with
    | none =>
      have t : uns rho (l :: c) = l :: uns rho c := by
        show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = l :: uns rho c
        rw [e]
      rw [t]
      exact And.intro (fun m hm => h.1 m (uns_mem rho m c hm).1) (uns_dist rho c h.2)
    | some b =>
      have t : uns rho (l :: c) = uns rho c := by
        show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = uns rho c
        rw [e]
      rw [t]
      exact uns_dist rho c h.2

theorem firstOpen_mem (rho : Nat -> Option Bool) (C : Clause) : forall F : CNF, firstOpen rho F = some C -> C ∈ F
  | [], h => nomatch h
  | D :: F, h => by
    cases e : clSat rho D with
    | true =>
      have h' : firstOpen rho F = some C := by
        have t : firstOpen rho (D :: F) = firstOpen rho F := by
          show (match clSat rho D with | true => firstOpen rho F | false => some D) = firstOpen rho F
          rw [e]
        rw [<- t]
        exact h
      exact List.Mem.tail _ (firstOpen_mem rho C F h')
    | false =>
      have h' : some D = some C := by
        have t : firstOpen rho (D :: F) = some D := by
          show (match clSat rho D with | true => firstOpen rho F | false => some D) = some D
          rw [e]
        rw [<- t]
        exact h
      cases h'
      exact List.Mem.head _

/-- Open distinct literals are counted among the free variables. -/
theorem free_split (n : Nat) : forall (ls : Clause) (rho : Nat -> Option Bool), OpenOK rho n ls -> Dist ls ->
    Exists fun f => free rho n = f + ls.length
  | [], rho, _, _ => Exists.intro (free rho n) rfl
  | l :: ls, rho, ho, hd => by
    have ⟨h1, h2⟩ := ho l (List.Mem.head _)
    have ho' : OpenOK (upd rho l.2 (!l.1)) n ls := fun m hm => by
      rw [upd_other rho l.2 m.2 (!l.1) (hd.1 m hm)]
      exact ho m (List.Mem.tail _ hm)
    have ⟨f, ef⟩ := free_split n ls (upd rho l.2 (!l.1)) ho' hd.2
    refine Exists.intro f ?_
    rw [<- free_upd rho l.2 (!l.1) h1 n h2, ef]
    rfl

theorem lvW_le (n : Nat) (c : (Nat -> Option Bool) -> Nat) (hc : forall r, c r <= B (free r n)) :
    forall (ls : Clause) (rho : Nat -> Option Bool) (f : Nat), free rho n = f + ls.length -> OpenOK rho n ls -> Dist ls ->
      lvW c rho ls <= G ls.length f
  | [], _, _, _, _, _ => Nat.le_refl 1
  | l :: ls, rho, f, ef, ho, hd => by
    have ⟨h1, h2⟩ := ho l (List.Mem.head _)
    have e1 : free (upd rho l.2 l.1) n = f + ls.length := by
      have t := free_upd rho l.2 l.1 h1 n h2
      rw [ef] at t
      exact Nat.succ.inj t
    have e2 : free (upd rho l.2 (!l.1)) n = f + ls.length := by
      have t := free_upd rho l.2 (!l.1) h1 n h2
      rw [ef] at t
      exact Nat.succ.inj t
    have ho' : OpenOK (upd rho l.2 (!l.1)) n ls := fun m hm => by
      rw [upd_other rho l.2 m.2 (!l.1) (hd.1 m hm)]
      exact ho m (List.Mem.tail _ hm)
    show c (upd rho l.2 l.1) + lvW c (upd rho l.2 (!l.1)) ls <= B (f + ls.length) + G ls.length f
    have a := hc (upd rho l.2 l.1)
    rw [e1] at a
    exact Nat.add_le_add a (lvW_le n c hc ls (upd rho l.2 (!l.1)) f e2 ho' hd.2)

theorem G_le (f : Nat) : forall j, j <= 3 -> G j f <= B (f + j)
  | 0, _ => B_pos f
  | 1, _ => B_step1 f
  | 2, _ => by
    show B (f + 1) + (B (f + 0) + 1) <= B (f + 2)
    rw [Nat.add_zero, <- Nat.add_assoc]
    exact B_step2 f
  | 3, _ => by
    show B (f + 2) + (B (f + 1) + (B (f + 0) + 1)) <= B (f + 3)
    rw [Nat.add_zero, <- Nat.add_assoc, <- Nat.add_assoc]
    exact Nat.le_refl _
  | j + 4, h => absurd h (Nat.not_succ_le_self 3 |> fun t => fun h' => t (Nat.le_trans (Nat.le_add_left 4 j) h'))

/-- The search from rho has at most B (free rho n) leaves. -/
theorem lv_bound (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C /\ C.length <= 3) :
    forall (t : Nat) (rho : Nat -> Option Bool), lv F t rho <= B (free rho n)
  | 0, rho => B_pos _
  | t + 1, rho => by
    cases e : firstOpen rho F with
    | none =>
      have t1 : lv F (t + 1) rho = 1 := by
        show (match firstOpen rho F with | none => 1 | some C => lvW (lv F t) rho (uns rho C)) = 1
        rw [e]
      rw [t1]
      exact B_pos _
    | some C =>
      have t1 : lv F (t + 1) rho = lvW (lv F t) rho (uns rho C) := by
        show (match firstOpen rho F with | none => 1 | some C => lvW (lv F t) rho (uns rho C)) = _
        rw [e]
      rw [t1]
      have ⟨hd, hv, hl⟩ := hF C (firstOpen_mem rho C F e)
      have ho : OpenOK rho n (uns rho C) := fun m hm =>
        have u := uns_mem rho m C hm
        And.intro u.2 (hv m u.1)
      have hd' := uns_dist rho C hd
      have ⟨f, ef⟩ := free_split n (uns rho C) rho ho hd'
      have a := lvW_le n (lv F t) (lv_bound F n hF t) (uns rho C) rho f ef ho hd'
      rw [ef]
      exact Nat.le_trans a (G_le f _ (Nat.le_trans (uns_len rho C) hl))

theorem free_none : forall n, free (fun _ => none) n = n
  | 0 => rfl
  | n + 1 => congrArg (fun x => x + 1) (free_none n)

/-- From the empty assignment: at most B(n) leaves. -/
theorem lv_empty (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C /\ C.length <= 3) (t : Nat) :
    lv F t (fun _ => none) <= B n := by
  have a := lv_bound F n hF t (fun _ => none)
  rw [free_none] at a
  exact a

end Found.Pnp328

#print axioms Found.Pnp328.B_pos
#print axioms Found.Pnp328.B_step1
#print axioms Found.Pnp328.B_step2
#print axioms Found.Pnp328.beq_of_ne
#print axioms Found.Pnp328.uns_mem
#print axioms Found.Pnp328.uns_len
#print axioms Found.Pnp328.uns_dist
#print axioms Found.Pnp328.firstOpen_mem
#print axioms Found.Pnp328.free_split
#print axioms Found.Pnp328.lvW_le
#print axioms Found.Pnp328.G_le
#print axioms Found.Pnp328.lv_bound
#print axioms Found.Pnp328.free_none
#print axioms Found.Pnp328.lv_empty
