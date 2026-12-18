/-
  hodge/CornerMem.lean — HODGE goal HC-T3a (lattice corners of the Riemann sums on a simplex): a list c of naturals
  is in corners d n (stmt/hodgef/Simplex) exactly when it has length d and sum c + d <= n, i.e. the cube with
  corner c/n and side 1/n lies in the standard simplex. Membership lemmas for append, filter, map, range and the
  fold that builds corners are proved by hand (the core list lemmas are avoided).
    fold_add, sumN_cons        sum of a list
    mem_app_or, mem_app_l, mem_app_r, mem_filter, filter_mem, mem_map_ex, map_mem
    loop_mem, loop_keep, range_mem
    fold_mem, fold_keep, fold_in
    corners_mem                c in corners d n gives length d and sum + d <= n
    corners_of                 the converse
  Lean 4 core plus stmt/hodgef/Simplex. Proofs by hand.
-/
import stmt.hodgef.Simplex

namespace CornerMem
open Open.HodgeF

theorem fold_add (a : Nat) : ∀ c : List Nat, c.foldl (· + ·) a = a + c.foldl (· + ·) 0
  | [] => (Nat.add_zero a).symm
  | x :: c => by
    show c.foldl (· + ·) (a + x) = a + c.foldl (· + ·) (0 + x)
    rw [fold_add (a + x) c, fold_add (0 + x) c, Nat.zero_add, Nat.add_assoc]

theorem sumN_cons (i : Nat) (c : List Nat) : sumN (i :: c) = i + sumN c := by
  show c.foldl (· + ·) (0 + i) = i + c.foldl (· + ·) 0
  rw [fold_add (0 + i) c, Nat.zero_add]

section
variable {α : Type}

theorem mem_app_or {x : α} : ∀ (s t : List α), x ∈ s ++ t → x ∈ s ∨ x ∈ t
  | [], _, h => Or.inr h
  | a :: s, t, h => by
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or s t h' with
      | inl hs => exact Or.inl (List.Mem.tail _ hs)
      | inr ht => exact Or.inr ht

theorem mem_app_l {x : α} : ∀ (s t : List α), x ∈ s → x ∈ s ++ t
  | [], _, h => nomatch h
  | a :: s, t, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l s t h')

theorem mem_app_r {x : α} : ∀ (s t : List α), x ∈ t → x ∈ s ++ t
  | [], _, h => h
  | _ :: s, t, h => List.Mem.tail _ (mem_app_r s t h)

theorem mem_filter (p : α → Bool) {x : α} : ∀ l : List α, x ∈ l.filter p → x ∈ l ∧ p x = true
  | [], h => nomatch h
  | a :: l, h => by
    match hp : p a with
    | true =>
      have h' : x ∈ a :: l.filter p := by
        have e : (a :: l).filter p = a :: l.filter p := by
          show (match p a with | true => a :: l.filter p | false => l.filter p) = a :: l.filter p
          rw [hp]
        rw [← e]
        exact h
      cases h' with
      | head _ => exact ⟨List.Mem.head _, hp⟩
      | tail _ h2 =>
        have r := mem_filter p l h2
        exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      have h' : x ∈ l.filter p := by
        have e : (a :: l).filter p = l.filter p := by
          show (match p a with | true => a :: l.filter p | false => l.filter p) = l.filter p
          rw [hp]
        rw [← e]
        exact h
      have r := mem_filter p l h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem filter_mem (p : α → Bool) {x : α} (hx : p x = true) : ∀ l : List α, x ∈ l → x ∈ l.filter p
  | [], h => nomatch h
  | a :: l, h => by
    match hp : p a with
    | true =>
      have e : (a :: l).filter p = a :: l.filter p := by
        show (match p a with | true => a :: l.filter p | false => l.filter p) = a :: l.filter p
        rw [hp]
      rw [e]
      cases h with
      | head _ => exact List.Mem.head _
      | tail _ h2 => exact List.Mem.tail _ (filter_mem p hx l h2)
    | false =>
      have e : (a :: l).filter p = l.filter p := by
        show (match p a with | true => a :: l.filter p | false => l.filter p) = l.filter p
        rw [hp]
      rw [e]
      cases h with
      | head _ => exact Bool.noConfusion (hp.symm.trans hx)
      | tail _ h2 => exact filter_mem p hx l h2

theorem mem_map_ex {β : Type} (f : α → β) {y : β} : ∀ l : List α, y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head _ => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x, hx, e⟩ := mem_map_ex f l h'
      exact ⟨x, List.Mem.tail _ hx, e⟩

theorem map_mem {β : Type} (f : α → β) {x : α} : ∀ l : List α, x ∈ l → f x ∈ l.map f
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (map_mem f l h')

end

theorem loop_keep {x : Nat} : ∀ (m : Nat) (l : List Nat), x ∈ l → x ∈ List.range.loop m l
  | 0, _, h => h
  | m + 1, l, h => loop_keep m (m :: l) (List.Mem.tail _ h)

theorem loop_mem {i : Nat} : ∀ (m : Nat) (l : List Nat), i < m → i ∈ List.range.loop m l
  | 0, _, h => absurd h (Nat.not_lt_zero i)
  | m + 1, l, h => by
    show i ∈ List.range.loop m (m :: l)
    cases Nat.lt_or_ge i m with
    | inl hl => exact loop_mem m (m :: l) hl
    | inr hg =>
      have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      exact loop_keep m (m :: l) (List.Mem.head _)

theorem range_mem (i n : Nat) (h : i < n) : i ∈ List.range n := loop_mem n [] h

section
variable {α : Type} (g : Nat → List α)

theorem fold_mem {x : α} : ∀ (l : List Nat) (a : List α),
    x ∈ l.foldl (fun acc i => acc ++ g i) a → x ∈ a ∨ ∃ i, i ∈ l ∧ x ∈ g i
  | [], _, h => Or.inl h
  | j :: l, a, h => by
    cases fold_mem l (a ++ g j) h with
    | inl h1 =>
      cases mem_app_or a (g j) h1 with
      | inl ha => exact Or.inl ha
      | inr hg => exact Or.inr ⟨j, List.Mem.head _, hg⟩
    | inr h2 =>
      obtain ⟨i, hi, hx⟩ := h2
      exact Or.inr ⟨i, List.Mem.tail _ hi, hx⟩

theorem fold_keep {x : α} : ∀ (l : List Nat) (a : List α), x ∈ a → x ∈ l.foldl (fun acc i => acc ++ g i) a
  | [], _, h => h
  | j :: l, a, h => fold_keep l (a ++ g j) (mem_app_l a (g j) h)

theorem fold_in {x : α} : ∀ (l : List Nat) (a : List α) (i : Nat), i ∈ l → x ∈ g i →
    x ∈ l.foldl (fun acc i => acc ++ g i) a
  | [], _, _, hi, _ => nomatch hi
  | j :: l, a, i, hi, hx => by
    cases hi with
    | head _ => exact fold_keep g l (a ++ g j) (mem_app_r a (g j) hx)
    | tail _ hi' => exact fold_in l (a ++ g j) i hi' hx

end

/-- **A corner has length d and sum + d <= n.** -/
theorem corners_mem : ∀ (d n : Nat) (c : List Nat), c ∈ corners d n → c.length = d ∧ sumN c + d ≤ n
  | 0, n, c, h => by
    cases h with
    | head _ => exact ⟨rfl, Nat.zero_le n⟩
    | tail _ h' => exact nomatch h'
  | d + 1, n, c, h => by
    cases fold_mem _ (List.range (n + 1)) [] h with
    | inl h0 => exact nomatch h0
    | inr h1 =>
      obtain ⟨i, _, hc⟩ := h1
      obtain ⟨c0, hc0, e⟩ := mem_map_ex (fun c => i :: c) _ hc
      have hf := mem_filter (fun c => decide (i + sumN c + d + 1 ≤ n)) (corners d n) hc0
      have hb : i + sumN c0 + d + 1 ≤ n := of_decide_eq_true hf.2
      have ih := corners_mem d n c0 hf.1
      rw [e]
      refine ⟨congrArg Nat.succ ih.1, ?_⟩
      rw [sumN_cons]
      exact hb

/-- **Conversely, a list of length d with sum + d <= n is a corner.** -/
theorem corners_of : ∀ (d n : Nat) (c : List Nat), c.length = d → sumN c + d ≤ n → c ∈ corners d n
  | 0, _, [], _, _ => List.Mem.head _
  | 0, _, _ :: _, hl, _ => Nat.noConfusion hl
  | d + 1, _, [], hl, _ => Nat.noConfusion hl
  | d + 1, n, i :: c0, hl, hs => by
    have hl0 : c0.length = d := Nat.succ.inj hl
    rw [sumN_cons] at hs
    have hb : i + sumN c0 + d + 1 ≤ n := hs
    have h1 : sumN c0 + d ≤ n :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left (sumN c0 + d) i) (Nat.le_of_eq (Nat.add_assoc i (sumN c0) d).symm))
        (Nat.le_trans (Nat.le_succ _) hb)
    have hi : i < n + 1 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right i (sumN c0))
        (Nat.le_trans (Nat.le_add_right _ d) (Nat.le_trans (Nat.le_succ _) hb)))
    have hc0 : c0 ∈ (corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n)) :=
      filter_mem (fun c => decide (i + sumN c + d + 1 ≤ n)) (decide_eq_true hb) _ (corners_of d n c0 hl0 h1)
    exact fold_in _ (List.range (n + 1)) [] i (range_mem i (n + 1) hi)
      (map_mem (fun c => i :: c) _ hc0)

end CornerMem
#print axioms CornerMem.fold_add
#print axioms CornerMem.sumN_cons
#print axioms CornerMem.mem_app_or
#print axioms CornerMem.mem_app_l
#print axioms CornerMem.mem_app_r
#print axioms CornerMem.mem_filter
#print axioms CornerMem.filter_mem
#print axioms CornerMem.mem_map_ex
#print axioms CornerMem.map_mem
#print axioms CornerMem.loop_keep
#print axioms CornerMem.loop_mem
#print axioms CornerMem.range_mem
#print axioms CornerMem.fold_mem
#print axioms CornerMem.fold_keep
#print axioms CornerMem.fold_in
#print axioms CornerMem.corners_mem
#print axioms CornerMem.corners_of
