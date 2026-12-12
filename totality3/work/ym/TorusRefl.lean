/-
  ym/TorusRefl — T45C-g7d step 1a: the link exchanges of the time reflection of the periodic box, in the link index
  of stmt/clay/WilsonG, idx(c₀, c₁, c₂, c₃, μ) = ((((c₀·2H + c₁)·2H + c₂)·2H + c₃)·4 + μ, c_d ∈ [0, 2H).  The time
  reflection t ↦ −t (t = c₀ − H) fixes the planes c₀ = 0 and c₀ = H; it sends the time-like link at c₀ to the one at
  2H − 1 − c₀ and the space-like link at c₀ to the one at 2H − c₀.  Every lower link (c₀ < H) has a smaller index
  than its mirror, and both are links of the box.
    stack            x < X, r < R ⇒ x·R + r < X·R
    idx_split        idx = c₀·(2H·2H·2H·4) + rest,  rest < 2H·2H·2H·4
    idx_lt_c0        c₀ < c₀' ⇒ idx(c₀, …) < idx(c₀', …)
    idx_lt_n         idx < nLinks-size (2H)⁴·4
    tp, sp           the time-like and space-like mirror pairs of the time coordinate (recursive, no subtraction)
    mirrorPairs      the pairs (lower link, mirror link)
    pairs_ok         every pair p has p.1 < p.2 < (2H)⁴·4
  Lean 4 core only, no axioms.
-/
import ym.RevPart

namespace TorusRefl

open LibRat LibRing

/-- the link index of (c₀, c₁, c₂, c₃, μ) -/
def idxL (H c0 c1 c2 c3 μ : Nat) : Nat := (((c0 * (2 * H) + c1) * (2 * H) + c2) * (2 * H) + c3) * 4 + μ

theorem stack {x X r R : Nat} (hx : x < X) (hr : r < R) : x * R + r < X * R := by
  have h1 : x * R + r < x * R + R := Nat.add_lt_add_left hr _
  have h2 : x * R + R = (x + 1) * R := by lib_nat
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 (RevBlock.mul_le_r R hx)

/-- the part of the index below the time coordinate -/
def restL (H c1 c2 c3 μ : Nat) : Nat := ((c1 * (2 * H) + c2) * (2 * H) + c3) * 4 + μ

theorem idx_split (H c0 c1 c2 c3 μ : Nat) :
    idxL H c0 c1 c2 c3 μ = c0 * ((2 * H) * ((2 * H) * ((2 * H) * 4))) + restL H c1 c2 c3 μ := by
  unfold idxL restL; lib_nat

theorem rest_lt (H c1 c2 c3 μ : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hμ : μ < 4) :
    restL H c1 c2 c3 μ < (2 * H) * ((2 * H) * ((2 * H) * 4)) := by
  have a : c3 * 4 + μ < (2 * H) * 4 := stack h3 hμ
  have b : c2 * ((2 * H) * 4) + (c3 * 4 + μ) < (2 * H) * ((2 * H) * 4) := stack h2 a
  have c : c1 * ((2 * H) * ((2 * H) * 4)) + (c2 * ((2 * H) * 4) + (c3 * 4 + μ)) < (2 * H) * ((2 * H) * ((2 * H) * 4)) :=
    stack h1 b
  have e : restL H c1 c2 c3 μ = c1 * ((2 * H) * ((2 * H) * 4)) + (c2 * ((2 * H) * 4) + (c3 * 4 + μ)) := by
    unfold restL; lib_nat
  rw [e]; exact c

/-- **a larger time coordinate gives a larger index** -/
theorem idx_lt_c0 (H c0 c0' c1 c2 c3 μ c1' c2' c3' μ' : Nat) (h : c0 < c0') (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) (hμ : μ < 4) : idxL H c0 c1 c2 c3 μ < idxL H c0' c1' c2' c3' μ' := by
  rw [idx_split, idx_split]
  exact Nat.lt_of_lt_of_le (stack h (rest_lt H c1 c2 c3 μ h1 h2 h3 hμ)) (Nat.le_add_right _ _)

/-- **every index of the box is below (2H)⁴·4** -/
theorem idx_lt_n (H c0 c1 c2 c3 μ : Nat) (h0 : c0 < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (hμ : μ < 4) : idxL H c0 c1 c2 c3 μ < (2 * H) * ((2 * H) * ((2 * H) * ((2 * H) * 4))) := by
  rw [idx_split]; exact stack h0 (rest_lt H c1 c2 c3 μ h1 h2 h3 hμ)

/-! ## the mirror pairs of the time coordinate (no subtraction) -/

/-- time-like mirror pairs (a, b), a + b + 1 = 2H, a < H -/
def tp : Nat → List (Nat × Nat)
  | 0 => []
  | H + 1 => (0, 2 * H + 1) :: (tp H).map (fun p => (p.1 + 1, p.2 + 1))

/-- space-like mirror pairs (a, b), a + b = 2H, 0 < a < H -/
def sp : Nat → List (Nat × Nat)
  | 0 => []
  | 1 => []
  | H + 2 => (1, 2 * H + 3) :: (sp (H + 1)).map (fun p => (p.1 + 1, p.2 + 1))

theorem mem_map_inv {A B : Type} (f : A → B) (b : B) : ∀ l : List A, b ∈ l.map f → ∃ a, a ∈ l ∧ b = f a
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨a, ha, e⟩ := mem_map_inv f b l h'
      exact ⟨a, List.Mem.tail _ ha, e⟩

theorem tp_mem : ∀ (H : Nat) (p : Nat × Nat), p ∈ tp H → p.1 < H ∧ H ≤ p.2 ∧ p.2 < 2 * H ∧ p.1 + p.2 + 1 = 2 * H
  | 0, _, h => nomatch h
  | H + 1, p, h => by
    cases h with
    | head =>
      refine ⟨Nat.succ_pos H, ?_, ?_, ?_⟩
      · show H + 1 ≤ 2 * H + 1
        exact Nat.add_le_add_right (by rw [show 2 * H = H + H by lib_nat]; exact Nat.le_add_right H H) 1
      · show 2 * H + 1 < 2 * (H + 1)
        rw [show 2 * (H + 1) = 2 * H + 1 + 1 by lib_nat]; exact Nat.lt_succ_self _
      · show 0 + (2 * H + 1) + 1 = 2 * (H + 1)
        lib_nat
    | tail _ h' =>
      obtain ⟨q, hq, rfl⟩ := mem_map_inv _ p (tp H) h'
      obtain ⟨q1, q2, q3, q4⟩ := tp_mem H q hq
      refine ⟨Nat.succ_lt_succ q1, Nat.succ_le_succ q2, ?_, ?_⟩
      · show q.2 + 1 < 2 * (H + 1)
        rw [show 2 * (H + 1) = 2 * H + 1 + 1 by lib_nat]
        exact Nat.lt_succ_of_lt (Nat.succ_lt_succ q3)
      · show q.1 + 1 + (q.2 + 1) + 1 = 2 * (H + 1)
        rw [show q.1 + 1 + (q.2 + 1) + 1 = (q.1 + q.2 + 1) + 2 by lib_nat, q4]
        lib_nat

theorem sp_mem : ∀ (H : Nat) (p : Nat × Nat), p ∈ sp H → 0 < p.1 ∧ p.1 < H ∧ H < p.2 ∧ p.2 < 2 * H ∧ p.1 + p.2 = 2 * H
  | 0, _, h => nomatch h
  | 1, _, h => nomatch h
  | H + 2, p, h => by
    cases h with
    | head =>
      refine ⟨Nat.succ_pos 0, Nat.succ_lt_succ (Nat.succ_pos H), ?_, ?_, ?_⟩
      · show H + 2 < 2 * H + 3
        rw [show 2 * H + 3 = (H + 2) + (H + 1) by lib_nat]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos H)
      · show 2 * H + 3 < 2 * (H + 2)
        rw [show 2 * (H + 2) = 2 * H + 3 + 1 by lib_nat]; exact Nat.lt_succ_self _
      · show 1 + (2 * H + 3) = 2 * (H + 2)
        lib_nat
    | tail _ h' =>
      obtain ⟨q, hq, rfl⟩ := mem_map_inv _ p (sp (H + 1)) h'
      obtain ⟨q0, q1, q2, q3, q4⟩ := sp_mem (H + 1) q hq
      refine ⟨Nat.succ_pos _, Nat.succ_lt_succ q1, Nat.succ_lt_succ q2, ?_, ?_⟩
      · show q.2 + 1 < 2 * (H + 2)
        rw [show 2 * (H + 2) = 2 * (H + 1) + 1 + 1 by lib_nat]
        exact Nat.lt_succ_of_lt (Nat.succ_lt_succ q3)
      · show q.1 + 1 + (q.2 + 1) = 2 * (H + 2)
        rw [show q.1 + 1 + (q.2 + 1) = (q.1 + q.2) + 2 by lib_nat, q4]
        lib_nat

/-! ## the link pairs -/

def flatL {A : Type} : List (List A) → List A
  | [] => []
  | l :: ls => l ++ flatL ls

/-- the time pairs for direction μ -/
def tpairs (H μ : Nat) : List (Nat × Nat) := cond (Nat.beq μ 0) (tp H) (sp H)

/-- all mirror pairs of links: (c₀, c₀') from the time pairs, c₁, c₂, c₃ < 2H, μ < 4 -/
def mirrorPairs (H : Nat) : List (Nat × Nat) :=
  flatL ((List.range (2 * H)).map fun c1 => flatL ((List.range (2 * H)).map fun c2 =>
    flatL ((List.range (2 * H)).map fun c3 => flatL ((List.range 4).map fun μ =>
      (tpairs H μ).map fun q => (idxL H q.1 c1 c2 c3 μ, idxL H q.2 c1 c2 c3 μ)))))

theorem mem_app_or {A : Type} (x : A) : ∀ l m : List A, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | a :: l, m, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or x l m h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_flat {A : Type} (x : A) : ∀ ls : List (List A), x ∈ flatL ls → ∃ l, l ∈ ls ∧ x ∈ l
  | [], h => nomatch h
  | l :: ls, h => by
    cases mem_app_or x l (flatL ls) h with
    | inl h1 => exact ⟨l, List.Mem.head _, h1⟩
    | inr h2 =>
      obtain ⟨l', hl', hx⟩ := mem_flat x ls h2
      exact ⟨l', List.Mem.tail _ hl', hx⟩

theorem mem_flatmap {A B : Type} (f : A → List B) (x : B) (l : List A) (h : x ∈ flatL (l.map f)) :
    ∃ a, a ∈ l ∧ x ∈ f a := by
  obtain ⟨m, hm, hx⟩ := mem_flat x _ h
  obtain ⟨a, ha, rfl⟩ := mem_map_inv f m l hm
  exact ⟨a, ha, hx⟩

theorem mem_loop' : ∀ (n : Nat) (acc : List Nat) (x : Nat), x ∈ List.range.loop n acc → x < n ∨ x ∈ acc
  | 0, _, _, h => Or.inr h
  | n + 1, acc, x, h => by
    have h' : x ∈ List.range.loop n (n :: acc) := h
    cases mem_loop' n (n :: acc) x h' with
    | inl h1 => exact Or.inl (Nat.lt_succ_of_lt h1)
    | inr h2 =>
      cases h2 with
      | head => exact Or.inl (Nat.lt_succ_self n)
      | tail _ h3 => exact Or.inr h3

theorem mem_range' {n x : Nat} (h : x ∈ List.range n) : x < n :=
  (mem_loop' n [] x h).elim id (fun h0 => nomatch h0)

theorem tpairs_mem (H μ : Nat) (q : Nat × Nat) (h : q ∈ tpairs H μ) : q.1 < q.2 ∧ q.2 < 2 * H := by
  unfold tpairs at h
  cases e : Nat.beq μ 0 with
  | true =>
    rw [e] at h
    obtain ⟨q1, q2, q3, _⟩ := tp_mem H q h
    exact ⟨Nat.lt_of_lt_of_le q1 q2, q3⟩
  | false =>
    rw [e] at h
    obtain ⟨_, q1, q2, q3, _⟩ := sp_mem H q h
    exact ⟨Nat.lt_trans q1 q2, q3⟩

/-- **every mirror pair is (lower, upper) with both links in the box** -/
theorem pairs_ok (H : Nat) (p : Nat × Nat) (h : p ∈ mirrorPairs H) :
    p.1 < p.2 ∧ p.2 < (2 * H) * ((2 * H) * ((2 * H) * ((2 * H) * 4))) := by
  obtain ⟨c1, h1, hp⟩ := mem_flatmap _ p _ h
  obtain ⟨c2, h2, hp⟩ := mem_flatmap _ p _ hp
  obtain ⟨c3, h3, hp⟩ := mem_flatmap _ p _ hp
  obtain ⟨μ, hμ, hp⟩ := mem_flatmap _ p _ hp
  obtain ⟨q, hq, rfl⟩ := mem_map_inv _ p _ hp
  have l1 : c1 < 2 * H := mem_range' h1
  have l2 : c2 < 2 * H := mem_range' h2
  have l3 : c3 < 2 * H := mem_range' h3
  have lμ : μ < 4 := mem_range' hμ
  have hq' := tpairs_mem H μ q hq
  exact ⟨idx_lt_c0 H q.1 q.2 c1 c2 c3 μ c1 c2 c3 μ hq'.1 l1 l2 l3 lμ, idx_lt_n H q.2 c1 c2 c3 μ hq'.2 l1 l2 l3 lμ⟩

end TorusRefl

#print axioms TorusRefl.stack
#print axioms TorusRefl.idx_split
#print axioms TorusRefl.rest_lt
#print axioms TorusRefl.idx_lt_c0
#print axioms TorusRefl.idx_lt_n
#print axioms TorusRefl.tp_mem
#print axioms TorusRefl.sp_mem
#print axioms TorusRefl.mem_range'
#print axioms TorusRefl.mem_flatmap
#print axioms TorusRefl.pairs_ok
