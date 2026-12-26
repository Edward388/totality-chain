/-
  T330 piece 2643. found/Pnp2643 -- W53s attack (l), step l1: a zero-sum block found by finite search.
  The columns g j (j < n) of t + 1 forms over Z_6 with n >= 10 (t + 1) have a nonempty subset whose sum is 0 mod 6 in
  every coordinate (zs_exists). Pnp2559.zsf_bound says that zero-sum free column lists are shorter. The subset is
  found by searching all 2^n subsets (sets n), so no excluded middle is used: if the search fails, the columns are
  zero-sum free, which contradicts the bound.
    * upd, sets, mem_map', mem_app_inv, mem_map_inv, beq_lt, beq_gt, beq_self, sets_hi, sets_cover, anyB, anyB_true,
      anyB_false, testZ, findL, findL_some, findL_none, zs_exists.
  CIC dependence: none.
-/
import found.Pnp2642
import found.Pnp2560
namespace Found.Pnp2643
set_option autoImplicit false
open Found.Pnp2557 (zz)
open Found.Pnp2558 (ss ZSF ss_congr)

/-- s with position n set to true. -/
def upd (s : Nat -> Bool) (n : Nat) (j : Nat) : Bool := cond (Nat.beq j n) true (s j)

/-- All subsets of the first n positions (false from n on). -/
def sets : Nat -> List (Nat -> Bool)
  | 0 => [fun _ => false]
  | n + 1 => sets n ++ (sets n).map (fun s => upd s n)

theorem mem_map' {A B : Type} (f : A -> B) (a : A) : forall l : List A, List.Mem a l -> List.Mem (f a) (l.map f)
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ h => .tail _ (mem_map' f a l h)

theorem mem_app_inv {A : Type} (a : A) : forall l r : List A, List.Mem a (l ++ r) -> List.Mem a l \/ List.Mem a r
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: l, r, .tail _ h => by
    cases mem_app_inv a l r h with
    | inl h' => exact Or.inl (.tail _ h')
    | inr h' => exact Or.inr h'

theorem mem_map_inv {A B : Type} (f : A -> B) (b : B) : forall l : List A, List.Mem b (l.map f) ->
    Exists fun a => List.Mem a l /\ f a = b
  | [], h => nomatch h
  | a :: _, .head _ => ⟨a, .head _, rfl⟩
  | _ :: l, .tail _ h => by
    obtain ⟨a, ha, e⟩ := mem_map_inv f b l h
    exact ⟨a, .tail _ ha, e⟩

theorem beq_lt (j n : Nat) (h : j < n) : Nat.beq j n = false := by
  cases e : Nat.beq j n with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e] at h; exact absurd h (Nat.lt_irrefl n)

theorem beq_gt (j n : Nat) (h : n + 1 ≤ j) : Nat.beq j n = false := by
  cases e : Nat.beq j n with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e] at h; exact absurd h (Nat.not_succ_le_self n)

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- Listed subsets are empty from n on. -/
theorem sets_hi : forall (n : Nat) (s : Nat -> Bool), List.Mem s (sets n) -> forall j, n ≤ j -> s j = false
  | 0, _, .head _, _, _ => rfl
  | 0, _, .tail _ h, _, _ => nomatch h
  | n + 1, s, h, j, hj => by
    cases mem_app_inv s _ _ h with
    | inl h1 => exact sets_hi n s h1 j (Nat.le_of_succ_le hj)
    | inr h2 =>
      obtain ⟨s0, h0, e⟩ := mem_map_inv _ s _ h2
      rw [<- e]
      show cond (Nat.beq j n) true (s0 j) = false
      rw [beq_gt j n hj]
      exact sets_hi n s0 h0 j (Nat.le_of_succ_le hj)

/-- **Every subset agrees below n with a listed one.** -/
theorem sets_cover (s : Nat -> Bool) : forall n : Nat,
    Exists fun s' => List.Mem s' (sets n) /\ forall j, j < n -> s' j = s j
  | 0 => ⟨fun _ => false, .head _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨s0, hm, ha⟩ := sets_cover s n
    cases e : s n with
    | false =>
      refine ⟨s0, Found.Pnp2640.mem_app_l _ _ _ hm, fun j hj => ?_⟩
      cases Found.Pnp2558.le_cases j n (Nat.le_of_lt_succ hj) with
      | inl h => rw [h, e]; exact sets_hi n s0 hm n (Nat.le_refl n)
      | inr h => exact ha j h
    | true =>
      refine ⟨upd s0 n, Found.Pnp2640.mem_app_r _ _ _ (mem_map' (fun s => upd s n) s0 _ hm), fun j hj => ?_⟩
      show cond (Nat.beq j n) true (s0 j) = s j
      cases Found.Pnp2558.le_cases j n (Nat.le_of_lt_succ hj) with
      | inl h => rw [h, e]; rw [beq_self n]; rfl
      | inr h => rw [beq_lt j n h]; exact ha j h

/-- Some position below n is set. -/
def anyB (s : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | n + 1 => s n || anyB s n

theorem anyB_true (s : Nat -> Bool) : forall n j, j < n -> s j = true -> anyB s n = true
  | n + 1, j, hj, hs => by
    show (s n || anyB s n) = true
    cases Found.Pnp2558.le_cases j n (Nat.le_of_lt_succ hj) with
    | inl h => rw [<- h, hs]; rfl
    | inr h => rw [anyB_true s n j h hs]; cases s n <;> rfl

theorem anyB_ex (s : Nat -> Bool) : forall n, anyB s n = true -> Exists fun j => j < n /\ s j = true
  | 0, h => nomatch h
  | n + 1, h => by
    cases e : s n with
    | true => exact ⟨n, Nat.lt_succ_self n, e⟩
    | false =>
      have h' : anyB s n = true := by
        have h2 : (s n || anyB s n) = true := h
        rw [e] at h2; exact h2
      obtain ⟨j, hj, hs⟩ := anyB_ex s n h'
      exact ⟨j, Nat.lt_succ_of_lt hj, hs⟩

theorem anyB_congr (s s' : Nat -> Bool) : forall n, (forall j, j < n -> s j = s' j) -> anyB s n = anyB s' n
  | 0, _ => rfl
  | n + 1, h => by
    show (s n || anyB s n) = (s' n || anyB s' n)
    rw [h n (Nat.lt_succ_self n), anyB_congr s s' n (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- The search test: zero sum and nonempty. -/
def testZ (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) (s : Nat -> Bool) : Bool :=
  Nat.beq (zz t (ss g s n)) 1 && anyB s n

def findL (p : (Nat -> Bool) -> Bool) : List (Nat -> Bool) -> Option (Nat -> Bool)
  | [] => none
  | s :: l => cond (p s) (some s) (findL p l)

theorem findL_some (p : (Nat -> Bool) -> Bool) : forall (l : List (Nat -> Bool)) (s : Nat -> Bool),
    findL p l = some s -> p s = true
  | [], _, h => nomatch h
  | a :: l, s, h => by
    cases e : p a with
    | true =>
      have h' : cond (p a) (some a) (findL p l) = some s := h
      rw [e] at h'
      cases h'; exact e
    | false =>
      have h' : cond (p a) (some a) (findL p l) = some s := h
      rw [e] at h'
      exact findL_some p l s h'

theorem findL_none (p : (Nat -> Bool) -> Bool) : forall (l : List (Nat -> Bool)), findL p l = none ->
    forall s, List.Mem s l -> p s = false
  | [], _, _, h => nomatch h
  | a :: l, h, s, hs => by
    cases e : p a with
    | true =>
      have h' : cond (p a) (some a) (findL p l) = none := h
      rw [e] at h'; cases h'
    | false =>
      have h' : cond (p a) (some a) (findL p l) = none := h
      rw [e] at h'
      cases hs with
      | head => exact e
      | tail _ hs' => exact findL_none p l h' s hs'

/-- **A nonempty zero-sum subset of n >= 10(t+1) columns, found by search.** -/
theorem zs_exists (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) (hn : 10 * (t + 1) ≤ n) :
    Exists fun s : Nat -> Bool => zz (t + 1) (ss g s n) = 1 /\ (Exists fun j => j < n /\ s j = true) := by
  cases e : findL (testZ (t + 1) g n) (sets n) with
  | some s =>
    have h := findL_some _ _ s e
    have h2 : (Nat.beq (zz (t + 1) (ss g s n)) 1 && anyB s n) = true := h
    cases e1 : Nat.beq (zz (t + 1) (ss g s n)) 1 with
    | false => rw [e1] at h2; cases h2
    | true =>
      rw [e1] at h2
      exact ⟨s, Nat.eq_of_beq_eq_true e1, anyB_ex s n h2⟩
  | none =>
    apply False.elim
    have hz : ZSF (t + 1) g n := by
      intro s hs j hj
      cases es : s j with
      | false => rfl
      | true =>
        apply False.elim
        obtain ⟨s', hm, ha⟩ := sets_cover s n
        have hf := findL_none _ _ e s' hm
        have hss : forall i, ss g s' n i = ss g s n i := ss_congr g s' s n ha
        have hzz : zz (t + 1) (ss g s' n) = 1 := by
          rw [Found.Pnp2558.zz_congr (t + 1) (ss g s' n) (ss g s n) hss]; exact hs
        have han : anyB s' n = true := by
          rw [anyB_congr s' s n ha]; exact anyB_true s n j hj es
        have ht : testZ (t + 1) g n s' = true := by
          show (Nat.beq (zz (t + 1) (ss g s' n)) 1 && anyB s' n) = true
          rw [hzz, han]; rfl
        rw [hf] at ht; cases ht
    exact absurd (Found.Pnp2559.zsf_bound t g n hz) (Nat.not_lt_of_le hn)

end Found.Pnp2643

#print axioms Found.Pnp2643.mem_map'
#print axioms Found.Pnp2643.mem_app_inv
#print axioms Found.Pnp2643.mem_map_inv
#print axioms Found.Pnp2643.beq_lt
#print axioms Found.Pnp2643.beq_gt
#print axioms Found.Pnp2643.beq_self
#print axioms Found.Pnp2643.sets_hi
#print axioms Found.Pnp2643.sets_cover
#print axioms Found.Pnp2643.anyB_true
#print axioms Found.Pnp2643.anyB_ex
#print axioms Found.Pnp2643.anyB_congr
#print axioms Found.Pnp2643.findL_some
#print axioms Found.Pnp2643.findL_none
#print axioms Found.Pnp2643.zs_exists
