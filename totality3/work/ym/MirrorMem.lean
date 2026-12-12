/-
  ym/MirrorMem — T45C-g7d step 1c: every lower link and its mirror form a pair of TorusRefl.mirrorPairs.
  Time-like (μ = 0): (a, b) with a < H, a + b + 1 = 2H; space-like (μ ≠ 0): (a, b) with 0 < a < H, a + b = 2H.
    mem_map_intro, mem_app_l, mem_app_r, mem_range_of_lt, mem_flat_intro   list membership
    tp_complete, sp_complete   the time pairs contain every such (a, b)
    mirror_mem                 (idxL a c₁ c₂ c₃ μ, idxL b c₁ c₂ c₃ μ) ∈ mirrorPairs H for (a, b) ∈ tpairs H μ
  Lean 4 core only, no axioms.
-/
import ym.TorusRefl

namespace MirrorMem

open TorusRefl

theorem mem_map_intro {A B : Type} (f : A → B) (x : A) : ∀ l : List A, x ∈ l → f x ∈ l.map f
  | [], h => nomatch h
  | y :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_intro f x l h')

theorem mem_app_l {A : Type} (x : A) : ∀ l m : List A, x ∈ l → x ∈ l ++ m
  | [], _, h => nomatch h
  | y :: l, m, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l x l m h')

theorem mem_app_r {A : Type} (x : A) : ∀ l m : List A, x ∈ m → x ∈ l ++ m
  | [], _, h => h
  | _ :: l, m, h => List.Mem.tail _ (mem_app_r x l m h)

theorem mem_loop_of : ∀ (n : Nat) (acc : List Nat) (k : Nat), (k < n ∨ k ∈ acc) → k ∈ List.range.loop n acc
  | 0, _, _, h => h.elim (fun hk => absurd hk (Nat.not_lt_zero _)) id
  | n + 1, acc, k, h => by
    show k ∈ List.range.loop n (n :: acc)
    refine mem_loop_of n (n :: acc) k ?_
    cases h with
    | inr h' => exact Or.inr (List.Mem.tail _ h')
    | inl hk =>
      cases Nat.lt_or_ge k n with
      | inl h1 => exact Or.inl h1
      | inr h2 =>
        have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) h2
        rw [e]; exact Or.inr (List.Mem.head _)

theorem mem_range_of_lt {n k : Nat} (h : k < n) : k ∈ List.range n := mem_loop_of n [] k (Or.inl h)

theorem mem_flat_intro {A : Type} (x : A) (f : Nat → List A) : ∀ (L : List Nat) (y : Nat), y ∈ L → x ∈ f y →
    x ∈ flatL (L.map f)
  | [], _, h, _ => nomatch h
  | z :: L, y, hy, hx => by
    show x ∈ f z ++ flatL (L.map f)
    cases hy with
    | head => exact mem_app_l x _ _ hx
    | tail _ h' => exact mem_app_r x _ _ (mem_flat_intro x f L y h' hx)

theorem le_two (H : Nat) : H ≤ 2 * H := by
  rw [show 2 * H = H + H by lib_nat]; exact Nat.le_add_right H H

/-- **the time-like pairs are complete** -/
theorem tp_complete : ∀ (H a b : Nat), a < H → a + b + 1 = 2 * H → (a, b) ∈ tp H
  | 0, _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | H + 1, 0, b, _, e => by
    have e' : b + 1 = 2 * H + 1 + 1 := (show b + 1 = 0 + b + 1 by lib_nat).trans (e.trans (by lib_nat))
    have hb : b = 2 * H + 1 := Nat.succ.inj e'
    rw [hb]; exact List.Mem.head _
  | H + 1, a + 1, 0, ha, e => by
    have e' : a + 1 + 1 = 2 * H + 1 + 1 := (show a + 1 + 1 = a + 1 + 0 + 1 by lib_nat).trans (e.trans (by lib_nat))
    have e2 : a = 2 * H := Nat.succ.inj (Nat.succ.inj e')
    have h1 : a < H := Nat.lt_of_succ_lt_succ ha
    rw [e2] at h1
    exact absurd (Nat.lt_of_lt_of_le h1 (le_two H)) (Nat.lt_irrefl _)
  | H + 1, a + 1, b + 1, ha, e => by
    have e2 : (a + b + 1) + 1 + 1 = 2 * H + 1 + 1 :=
      (show (a + b + 1) + 1 + 1 = a + 1 + (b + 1) + 1 by lib_nat).trans (e.trans (by lib_nat))
    have e' : a + b + 1 = 2 * H := Nat.succ.inj (Nat.succ.inj e2)
    exact List.Mem.tail _ (mem_map_intro (fun p : Nat × Nat => (p.1 + 1, p.2 + 1)) (a, b) (tp H)
      (tp_complete H a b (Nat.lt_of_succ_lt_succ ha) e'))

/-- **the space-like pairs are complete** -/
theorem sp_complete : ∀ (H a b : Nat), 0 < a → a < H → a + b = 2 * H → (a, b) ∈ sp H
  | 0, _, _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | 1, 0, _, h0, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | 1, a + 1, _, _, ha, _ => absurd (Nat.lt_of_succ_lt_succ ha) (Nat.not_lt_zero _)
  | H + 2, 0, _, h0, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | H + 2, 1, b, _, _, e => by
    have e' : b + 1 = 2 * H + 3 + 1 := (show b + 1 = 1 + b by lib_nat).trans (e.trans (by lib_nat))
    have hb : b = 2 * H + 3 := Nat.succ.inj e'
    rw [hb]; exact List.Mem.head _
  | H + 2, a + 2, 0, _, ha, e => by
    have e' : a + 2 = 2 * H + 4 := (show a + 2 = a + 2 + 0 by rfl).trans (e.trans (by lib_nat))
    have h1 : a < H := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ ha)
    have e2 : a = 2 * H + 2 := Nat.succ.inj (Nat.succ.inj (show a + 1 + 1 = 2 * H + 2 + 1 + 1 from e'.trans (by lib_nat)))
    rw [e2] at h1
    exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_trans (le_two H) (Nat.le_add_right _ 2))) (Nat.lt_irrefl _)
  | H + 2, a + 2, b + 1, _, ha, e => by
    have e2 : (a + 1 + b) + 1 + 1 = 2 * (H + 1) + 1 + 1 :=
      (show (a + 1 + b) + 1 + 1 = a + 2 + (b + 1) by lib_nat).trans (e.trans (by lib_nat))
    have e' : a + 1 + b = 2 * (H + 1) := Nat.succ.inj (Nat.succ.inj e2)
    exact List.Mem.tail _ (mem_map_intro (fun p : Nat × Nat => (p.1 + 1, p.2 + 1)) (a + 1, b) (sp (H + 1))
      (sp_complete (H + 1) (a + 1) b (Nat.succ_pos a) (Nat.lt_of_succ_lt_succ ha) e'))

/-- **a lower link and its mirror form a pair** -/
theorem mirror_mem (H a b c1 c2 c3 μ : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hμ : μ < 4)
    (hq : (a, b) ∈ tpairs H μ) : (idxL H a c1 c2 c3 μ, idxL H b c1 c2 c3 μ) ∈ mirrorPairs H :=
  mem_flat_intro _ _ _ c1 (mem_range_of_lt h1) (mem_flat_intro _ _ _ c2 (mem_range_of_lt h2)
    (mem_flat_intro _ _ _ c3 (mem_range_of_lt h3) (mem_flat_intro _ _ _ μ (mem_range_of_lt hμ)
      (mem_map_intro (fun q : Nat × Nat => (idxL H q.1 c1 c2 c3 μ, idxL H q.2 c1 c2 c3 μ)) (a, b) _ hq))))

theorem tpairs_time (H a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H) : (a, b) ∈ tpairs H 0 :=
  tp_complete H a b ha e

theorem tpairs_space (H a b μ : Nat) (hμ : Nat.beq μ 0 = false) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H) :
    (a, b) ∈ tpairs H μ := by
  unfold tpairs; rw [hμ]; exact sp_complete H a b h0 ha e

end MirrorMem

#print axioms MirrorMem.mem_map_intro
#print axioms MirrorMem.mem_app_l
#print axioms MirrorMem.mem_app_r
#print axioms MirrorMem.mem_range_of_lt
#print axioms MirrorMem.mem_flat_intro
#print axioms MirrorMem.tp_complete
#print axioms MirrorMem.sp_complete
#print axioms MirrorMem.mirror_mem
#print axioms MirrorMem.tpairs_time
#print axioms MirrorMem.tpairs_space
