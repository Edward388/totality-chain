/-
  hodge/AlgSplit.lean — T41 goal G758a-6 (tool): the coverage check of an AlgLat<m> certificate table in pieces.
  For large degrees m the single rfl `balAll m = T.map (·.1)` overflows the stack or the memory. Here balAll m is cut
  into the pieces
      piece m k x = ((nd m k x).map (x :: ·)).filter (Indecomp.bal m)     (length k + 1, first entry x),
  and a table given piecewise, TT k x, covers balAll m as soon as every piece is checked on its own:
      (∀ k < 6, ∀ x < m, 1 ≤ x → (TT k x).all rowOk ∧ piece m k x = (TT k x).map (·.1))  ⇒  balAll m ⊆ AlgL.
  The bounded quantifiers are discharged by nested conjunctions (allLt), so an instance file proves each piece by
  its own rfl.
    mem_filter, mem_filter_of, mem_cat, mem_range     list membership by hand
    piece_of        l ∈ balAll m  ⇒  ∃ k < 6, ∃ x < m, Nat.ble 1 x = true ∧ l ∈ piece m k x
    allLt, of_allLt bounded quantifier as a nested conjunction
    split_main      the coverage theorem above
  Lean 4 core plus hodge/AlgLat.
-/
import hodge.AlgLat

namespace AlgSplit
open AlgPred AlgPerm AlgCheck AlgLat

abbrev Row := List Nat × List Nat × List Nat

theorem filter_t {α : Type} (p : α → Bool) (a : α) (l : List α) (h : p a = true) :
    (a :: l).filter p = a :: l.filter p := by
  show (match p a with | true => a :: l.filter p | false => l.filter p) = _
  rw [h]

theorem filter_f {α : Type} (p : α → Bool) (a : α) (l : List α) (h : p a = false) :
    (a :: l).filter p = l.filter p := by
  show (match p a with | true => a :: l.filter p | false => l.filter p) = _
  rw [h]

theorem mem_filter {α : Type} (p : α → Bool) : ∀ (L : List α) (y : α), y ∈ L.filter p → y ∈ L ∧ p y = true
  | [], _, h => nomatch h
  | a :: t, y, h => by
    cases ha : p a with
    | true =>
      rw [filter_t p a t ha] at h
      cases h with
      | head => exact ⟨List.Mem.head t, ha⟩
      | tail _ h' =>
        have r := mem_filter p t y h'
        exact ⟨List.Mem.tail a r.1, r.2⟩
    | false =>
      rw [filter_f p a t ha] at h
      have r := mem_filter p t y h
      exact ⟨List.Mem.tail a r.1, r.2⟩

theorem mem_filter_of {α : Type} (p : α → Bool) : ∀ (L : List α) (y : α), y ∈ L → p y = true → y ∈ L.filter p
  | [], _, h, _ => nomatch h
  | a :: t, y, h, hp => by
    cases ha : p a with
    | true =>
      rw [filter_t p a t ha]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail a (mem_filter_of p t y h' hp)
    | false =>
      rw [filter_f p a t ha]
      cases h with
      | head => rw [ha] at hp; exact Bool.noConfusion hp
      | tail _ h' => exact mem_filter_of p t y h' hp

theorem mem_append {α : Type} : ∀ (a b : List α) (y : α), y ∈ a ++ b → y ∈ a ∨ y ∈ b
  | [], _, _, h => Or.inr h
  | x :: t, b, y, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head t)
    | tail _ h' =>
      cases mem_append t b y h' with
      | inl h1 => exact Or.inl (List.Mem.tail x h1)
      | inr h2 => exact Or.inr h2

theorem mem_cat : ∀ (L : List (List (List Nat))) (y : List Nat), y ∈ cat L → ∃ M, M ∈ L ∧ y ∈ M
  | [], _, h => nomatch h
  | M :: t, y, h => by
    cases mem_append M (cat t) y h with
    | inl h1 => exact ⟨M, List.Mem.head t, h1⟩
    | inr h2 =>
      have ⟨M', hM', hy⟩ := mem_cat t y h2
      exact ⟨M', List.Mem.tail M hM', hy⟩

theorem loop_mem : ∀ (n : Nat) (acc : List Nat) (x : Nat), x ∈ List.range.loop n acc → x < n ∨ x ∈ acc
  | 0, _, _, h => Or.inr h
  | n + 1, acc, x, h => by
    cases loop_mem n (n :: acc) x h with
    | inl h1 => exact Or.inl (Nat.lt_succ_of_lt h1)
    | inr h2 =>
      cases h2 with
      | head => exact Or.inl (Nat.lt_succ_self n)
      | tail _ h3 => exact Or.inr h3

theorem mem_range (m x : Nat) (h : x ∈ List.range m) : x < m :=
  match loop_mem m [] x h with
  | Or.inl h1 => h1
  | Or.inr h2 => nomatch h2

/-- the piece of balAll m of length k + 1 with first entry x -/
def piece (m k x : Nat) : List (List Nat) := ((nd m k x).map (fun t => x :: t)).filter (Indecomp.bal m)

theorem piece_of (m : Nat) (l : List Nat) (hl : l ∈ balAll m) :
    ∃ k x, k < 6 ∧ x < m ∧ Nat.ble 1 x = true ∧ l ∈ piece m k x := by
  have ⟨h1, hb⟩ := mem_filter (Indecomp.bal m) _ l hl
  have ⟨M, hM, hlM⟩ := mem_cat _ l h1
  have ⟨k, hk, ek⟩ := mem_map (fun k => nd m (k + 1) 1) (List.range 6) M hM
  rw [← ek] at hlM
  have hlM' : l ∈ cat (((List.range m).filter (fun x => Nat.ble 1 x)).map
      (fun x => (nd m k x).map (fun t => x :: t))) := hlM
  have ⟨M2, hM2, hl2⟩ := mem_cat _ l hlM'
  have ⟨x, hx, ex⟩ := mem_map (fun x => (nd m k x).map (fun t => x :: t)) _ M2 hM2
  have ⟨hxr, hx1⟩ := mem_filter (fun x => Nat.ble 1 x) _ x hx
  rw [← ex] at hl2
  exact ⟨k, x, mem_range 6 k hk, mem_range m x hxr, hx1, mem_filter_of (Indecomp.bal m) _ l hl2 hb⟩

/-- bounded quantifier as a nested conjunction: allLt n p = p 0 ∧ … ∧ p (n − 1) -/
def allLt (p : Nat → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => allLt p n ∧ p n

theorem of_allLt (p : Nat → Prop) : ∀ n, allLt p n → ∀ x, x < n → p x
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | n + 1, h, x, hx =>
    match Nat.lt_or_ge x n with
    | Or.inl hl => of_allLt p n h.1 x hl
    | Or.inr hge =>
      have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ hx) hge
      e ▸ h.2

/-- what an instance proves for one piece -/
def PieceOk (m : Nat) (G : List (List Nat)) (f : Nat) (TT : Nat → Nat → List Row) (k x : Nat) : Prop :=
  Nat.ble 1 x = true → (TT k x).all (rowOk m G f) = true ∧ piece m k x = (TT k x).map (fun e => e.1)

/-- **Piecewise coverage.** -/
theorem split_main (m : Nat) (G : List (List Nat)) (f : Nat) (TT : Nat → Nat → List Row)
    (h : allLt (fun k => allLt (fun x => PieceOk m G f TT k x) m) 6) (l : List Nat) (hl : l ∈ balAll m) :
    AlgL m G l := by
  have ⟨k, x, hk, hx, h1, hp⟩ := piece_of m l hl
  have hpk := of_allLt _ 6 h k hk
  have ⟨hok, hcov⟩ := of_allLt _ m hpk x hx h1
  rw [hcov] at hp
  exact table_cover m G f (TT k x) hok l hp

end AlgSplit

#print axioms AlgSplit.filter_t
#print axioms AlgSplit.filter_f
#print axioms AlgSplit.mem_filter
#print axioms AlgSplit.mem_filter_of
#print axioms AlgSplit.mem_append
#print axioms AlgSplit.mem_cat
#print axioms AlgSplit.loop_mem
#print axioms AlgSplit.mem_range
#print axioms AlgSplit.piece_of
#print axioms AlgSplit.of_allLt
#print axioms AlgSplit.split_main
