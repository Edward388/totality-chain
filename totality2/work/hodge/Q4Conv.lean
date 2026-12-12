/-
  hodge/Q4Conv.lean — T41 cycle 932 (goal G587b, general k): the converse of the q = 4 criterion. Write k = a + e
  (0 < a, 0 < e). The q = 4 orbit character is
    c = [4a + 3e, 3a + 2e, 2a + e, a, 4e]   at m = 4a + 4e        (= QFam(4, a + e, a))
  and if it is decomposable then a = e (k = 2a), e = 2a (k = 3a) or a = 2e (2k = 3a). With SplitFalse (q4_half,
  q4_third, q4_twothird) this is the complete criterion for every k:
    indecomposable  ⇔  k ≠ 2a ∧ k ≠ 3a ∧ 2k ≠ 3a.
  Proof: a split has a part of length 1 or 2 (5 = 1 + 4 = 2 + 3); a balanced singleton is m/2 and a balanced pair
  sums to m (PairReduce.single_iff, PairIff.pair_iff); the 5 singletons and 25 ordered pairs are settled by linear
  arithmetic in a, e (generated case list, hand proofs).

  Lean 4 core plus hodge/SplitFalse, hodge/PairReduce, hodge/Unscale (mul_cancel), hodge/BalAppend (add_cancel).
-/
import hodge.SplitFalse
import hodge.PairReduce
import hodge.Unscale

namespace Q4Conv
open Indecomp SplitFalse

theorem big (S T d : Nat) (h : S = T + d) (hd : 0 < d) : S ≠ T := by
  intro e; rw [e] at h
  have : T + 0 = T + d := by rw [Nat.add_zero]; exact h
  exact absurd (BalAppend.add_cancel _ _ _ this).symm (Nat.ne_of_gt hd)

theorem small (S T d : Nat) (h : T = S + d) (hd : 0 < d) : S ≠ T := by
  intro e; rw [e] at h
  have : T + 0 = T + d := by rw [Nat.add_zero]; exact h
  exact absurd (BalAppend.add_cancel _ _ _ this).symm (Nat.ne_of_gt hd)

def L (a e : Nat) : List Nat := [4 * a + 3 * e, 3 * a + 2 * e, 2 * a + e, a, 4 * e]

theorem mem5 {x v0 v1 v2 v3 v4 : Nat} (h : x ∈ [v0, v1, v2, v3, v4]) :
    x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4 := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => cases h with
    | head => exact Or.inr (Or.inl rfl)
    | tail _ h => cases h with
      | head => exact Or.inr (Or.inr (Or.inl rfl))
      | tail _ h => cases h with
        | head => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | tail _ h => cases h with
          | head => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | tail _ h => exact nomatch h

theorem pair_cases (a e x y : Nat) (ha : 0 < a) (he : 0 < e) (hx : x ∈ L a e) (hy : y ∈ L a e)
    (h : x + y = 4 * a + 4 * e) : a = e ∨ e = a + a ∨ a = e + e := by
  rcases mem5 hx with hx | hx | hx | hx | hx <;> rcases mem5 hy with hy | hy | hy | hy | hy <;> rw [hx, hy] at h
  · exact absurd h (big _ _ _ (by lib_nat : (4 * a + 3 * e) + (4 * a + 3 * e) = (4 * a + 4 * e) + (4 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (4 * a + 3 * e) + (3 * a + 2 * e) = (4 * a + 4 * e) + (3 * a + 1 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (4 * a + 3 * e) + (2 * a + e) = (4 * a + 4 * e) + (2 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · have h2 : (4 * a + 3 * e) + a = (4 * a + 3 * e) + e := by rw [show (4 * a + 3 * e) + a = (4 * a + 3 * e) + a by lib_nat, h]; lib_nat
    exact Or.inl (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (big _ _ _ (by lib_nat : (4 * a + 3 * e) + (4 * e) = (4 * a + 4 * e) + (0 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) he) (Nat.le_add_left _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (3 * a + 2 * e) + (4 * a + 3 * e) = (4 * a + 4 * e) + (3 * a + 1 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (3 * a + 2 * e) + (3 * a + 2 * e) = (4 * a + 4 * e) + (2 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · have h2 : (4 * a + 3 * e) + a = (4 * a + 3 * e) + e := by rw [show (4 * a + 3 * e) + a = (3 * a + 2 * e) + (2 * a + e) by lib_nat, h]; lib_nat
    exact Or.inl (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = ((3 * a + 2 * e) + a) + (0 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) he) (Nat.le_add_left _ _)))
  · have h2 : (3 * a + 4 * e) + (e + e) = (3 * a + 4 * e) + a := by rw [show (3 * a + 4 * e) + (e + e) = (3 * a + 2 * e) + (4 * e) by lib_nat, h]; lib_nat
    exact Or.inr (Or.inr (BalAppend.add_cancel _ _ _ h2).symm)
  · exact absurd h (big _ _ _ (by lib_nat : (2 * a + e) + (4 * a + 3 * e) = (4 * a + 4 * e) + (2 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · have h2 : (4 * a + 3 * e) + a = (4 * a + 3 * e) + e := by rw [show (4 * a + 3 * e) + a = (2 * a + e) + (3 * a + 2 * e) by lib_nat, h]; lib_nat
    exact Or.inl (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = ((2 * a + e) + (2 * a + e)) + (0 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) he) (Nat.le_add_left _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = ((2 * a + e) + a) + (1 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) ha) (Nat.le_add_right _ _)))
  · have h2 : (2 * a + 4 * e) + e = (2 * a + 4 * e) + (a + a) := by rw [show (2 * a + 4 * e) + e = (2 * a + e) + (4 * e) by lib_nat, h]; lib_nat
    exact Or.inr (Or.inl (BalAppend.add_cancel _ _ _ h2))
  · have h2 : (4 * a + 3 * e) + a = (4 * a + 3 * e) + e := by rw [show (4 * a + 3 * e) + a = a + (4 * a + 3 * e) by lib_nat, h]; lib_nat
    exact Or.inl (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = (a + (3 * a + 2 * e)) + (0 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) he) (Nat.le_add_left _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = (a + (2 * a + e)) + (1 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = (a + a) + (2 * a + 4 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = (a + (4 * e)) + (3 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (4 * e) + (4 * a + 3 * e) = (4 * a + 4 * e) + (0 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) he) (Nat.le_add_left _ _)))
  · have h2 : (3 * a + 4 * e) + (e + e) = (3 * a + 4 * e) + a := by rw [show (3 * a + 4 * e) + (e + e) = (4 * e) + (3 * a + 2 * e) by lib_nat, h]; lib_nat
    exact Or.inr (Or.inr (BalAppend.add_cancel _ _ _ h2).symm)
  · have h2 : (2 * a + 4 * e) + e = (2 * a + 4 * e) + (a + a) := by rw [show (2 * a + 4 * e) + e = (4 * e) + (2 * a + e) by lib_nat, h]; lib_nat
    exact Or.inr (Or.inl (BalAppend.add_cancel _ _ _ h2))
  · exact absurd h (small _ _ _ (by lib_nat : 4 * a + 4 * e = ((4 * e) + a) + (3 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · have h2 : (4 * e) + (4 * e) = (4 * e) + (4 * a) := by rw [show (4 * e) + (4 * e) = (4 * e) + (4 * e) by lib_nat, h]; lib_nat
    exact Or.inl (Unscale.mul_cancel 4 _ _ (Nat.succ_pos 3) (BalAppend.add_cancel _ _ _ h2)).symm

theorem single_case (a e x : Nat) (ha : 0 < a) (he : 0 < e) (hx : x ∈ L a e) (h : x + x = 4 * a + 4 * e) :
    a = e ∨ e = a + a ∨ a = e + e :=
  pair_cases a e x x ha he hx hx h

theorem mem_app_inv {α : Type} (y : α) : ∀ (l r : List α), y ∈ l ++ r → y ∈ l ∨ y ∈ r
  | [], _, h => Or.inr h
  | _ :: l, r, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' => cases mem_app_inv y l r h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_flatMap_inv {α β : Type} (f : α → List β) (y : β) : ∀ l : List α, y ∈ l.flatMap f → ∃ p, p ∈ l ∧ y ∈ f p
  | [], h => nomatch h
  | q :: l, h => by
    have h' : y ∈ f q ++ l.flatMap f := h
    cases mem_app_inv y _ _ h' with
    | inl h1 => exact ⟨q, List.Mem.head _, h1⟩
    | inr h2 => cases mem_flatMap_inv f y l h2 with
      | intro p hp => exact ⟨p, List.Mem.tail _ hp.1, hp.2⟩

theorem splits_props : ∀ (l A B : List Nat), (A, B) ∈ splits l →
    A.length + B.length = l.length ∧ (∀ x, x ∈ A → x ∈ l) ∧ (∀ x, x ∈ B → x ∈ l)
  | [], A, B, h => by
    have e : (A, B) = (([] : List Nat), ([] : List Nat)) := by
      cases h with
      | head => rfl
      | tail _ h' => exact nomatch h'
    injection e with e1 e2
    subst e1; subst e2
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx; cases hx
    · intro x hx; cases hx
  | z :: l, A, B, h => by
    cases mem_flatMap_inv _ _ (splits l) h with
    | intro p hp =>
      have ih := splits_props l p.1 p.2 hp.1
      cases hp.2 with
      | head =>
        refine ⟨?_, fun x hx => ?_, fun x hx => List.Mem.tail _ (ih.2.2 x hx)⟩
        · show (p.1.length + 1) + p.2.length = l.length + 1
          rw [← ih.1]; exact Nat.succ_add _ _
        · cases hx with
          | head => exact List.Mem.head _
          | tail _ hx' => exact List.Mem.tail _ (ih.2.1 x hx')
      | tail _ h2 => cases h2 with
        | head =>
          refine ⟨?_, fun x hx => List.Mem.tail _ (ih.2.1 x hx), fun x hx => ?_⟩
          · show p.1.length + (p.2.length + 1) = l.length + 1
            rw [← ih.1]; rfl
          · cases hx with
            | head => exact List.Mem.head _
            | tail _ hx' => exact List.Mem.tail _ (ih.2.2 x hx')
        | tail _ h3 => exact nomatch h3

theorem all_false {α : Type} (f : α → Bool) : ∀ l : List α, l.all f = false → ∃ x, x ∈ l ∧ f x = false
  | [], h => nomatch h
  | y :: l, h => by
    cases hy : f y with
    | false => exact ⟨y, List.Mem.head _, hy⟩
    | true =>
      have h' : (f y && l.all f) = false := h
      rw [hy] at h'
      cases all_false f l h' with
      | intro x hx => exact ⟨x, List.Mem.tail _ hx.1, hx.2⟩

/-- A decomposable character has a nonempty balanced part of length 1 or 2 when its length is 5. -/
theorem small_part (m : Nat) (c : List Nat) (hl : c.length = 5) (h : indec m c = false) :
    (∃ x, bal m [x] = true ∧ x ∈ c) ∨ (∃ x y, bal m [x, y] = true ∧ x ∈ c ∧ y ∈ c) := by
  cases all_false _ (splits c) h with
  | intro sp hsp =>
    have hp := splits_props c sp.1 sp.2 hsp.1
    have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal m sp.1 && bal m sp.2)) = false := hsp.2
    cases h1 : sp.1.isEmpty with
    | true => rw [h1] at hf; exact nomatch hf
    | false => cases h2 : sp.2.isEmpty with
      | true => rw [h1, h2] at hf; exact nomatch hf
      | false =>
        cases hA : bal m sp.1 with
        | false => rw [h1, h2, hA] at hf; exact nomatch hf
        | true => cases hB : bal m sp.2 with
          | false => rw [h1, h2, hA, hB] at hf; exact nomatch hf
          | true =>
            have hsum := hp.1
            rw [hl] at hsum
            -- lengths: both ≥ 1, sum 5
            cases hA1 : sp.1 with
            | nil => rw [hA1] at h1; exact nomatch h1
            | cons x1 t1 => cases t1 with
              | nil => exact Or.inl ⟨x1, by rw [← hA1]; exact hA, hp.2.1 x1 (by rw [hA1]; exact List.Mem.head _)⟩
              | cons x2 t2 => cases t2 with
                | nil => exact Or.inr ⟨x1, x2, by rw [← hA1]; exact hA, hp.2.1 x1 (by rw [hA1]; exact List.Mem.head _),
                    hp.2.1 x2 (by rw [hA1]; exact List.Mem.tail _ (List.Mem.head _))⟩
                | cons x3 t3 =>
                  cases hB1 : sp.2 with
                  | nil => rw [hB1] at h2; exact nomatch h2
                  | cons y1 u1 => cases u1 with
                    | nil => exact Or.inl ⟨y1, by rw [← hB1]; exact hB, hp.2.2 y1 (by rw [hB1]; exact List.Mem.head _)⟩
                    | cons y2 u2 => cases u2 with
                      | nil => exact Or.inr ⟨y1, y2, by rw [← hB1]; exact hB, hp.2.2 y1 (by rw [hB1]; exact List.Mem.head _),
                          hp.2.2 y2 (by rw [hB1]; exact List.Mem.tail _ (List.Mem.head _))⟩
                      | cons y3 u3 =>
                        rw [hA1, hB1] at hsum
                        have : t3.length + 3 + (u3.length + 3) = 5 := hsum
                        have h6 : 6 ≤ t3.length + 3 + (u3.length + 3) :=
                          Nat.add_le_add (Nat.le_add_left 3 _) (Nat.le_add_left 3 _)
                        rw [this] at h6
                        exact absurd h6 (Nat.not_le_of_lt (Nat.lt_succ_self 5))

theorem mem_bounds (a e x : Nat) (ha : 0 < a) (he : 0 < e) (hx : x ∈ L a e) : 0 < x ∧ x < 4 * a + 4 * e := by
  rcases mem5 hx with h | h | h | h | h <;> rw [h]
  · exact ⟨Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _),
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self 3) he) _⟩
  · exact ⟨Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _),
      Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self 3) ha) (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_succ 3)) he)⟩
  · exact ⟨Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _),
      Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_succ 3)) ha)
        (by rw [show 4 * e = e + 3 * e by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 2) he))⟩
  · refine ⟨ha, ?_⟩
    rw [show 4 * a + 4 * e = a + (3 * a + 4 * e) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _))
  · refine ⟨Nat.mul_pos (Nat.succ_pos 3) he, ?_⟩
    rw [Nat.add_comm]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 3) ha)

theorem m_form (a e : Nat) (ha : 0 < a) : 4 * a + 4 * e = (4 * (a - 1) + 4 * e + 2) + 2 := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a' => show 4 * (a' + 1) + 4 * e = (4 * a' + 4 * e + 2) + 2; lib_nat

/-- **Converse of the q = 4 criterion, every k = a + e.** -/
theorem q4_converse (a e : Nat) (ha : 0 < a) (he : 0 < e) (h : indec (4 * a + 4 * e) (L a e) = false) :
    a = e ∨ e = a + a ∨ a = e + e := by
  have hm := m_form a e ha
  cases small_part _ (L a e) rfl h with
  | inl h1 =>
    cases h1 with
    | intro x hx =>
      have bx := mem_bounds a e x ha he hx.2
      have hb := hx.1
      rw [hm] at hb
      have s := (PairReduce.single_iff _ x bx.1 (by rw [← hm]; exact bx.2)).1 hb
      rw [← hm] at s
      exact single_case a e x ha he hx.2 s
  | inr h2 =>
    cases h2 with
    | intro x hx => cases hx with
      | intro y hy =>
        have bx := mem_bounds a e x ha he hy.2.1
        have byy := mem_bounds a e y ha he hy.2.2
        have hb := hy.1
        rw [hm] at hb
        have s := (PairIff.pair_iff _ x y bx.1 byy.1 (by rw [← hm]; exact bx.2) (by rw [← hm]; exact byy.2)).1 hb
        rw [← hm] at s
        exact pair_cases a e x y ha he hy.2.1 hy.2.2 s

/-- L a e is the q = 4 orbit character QFam(4, a + e, a). -/
theorem L_eq (a e : Nat) : PermSum.gl (fun i => a + i * (a + e)) 4 ++ [4 * (a + e) - 4 * a] = L a e := by
  show [a + 3 * (a + e), a + 2 * (a + e), a + 1 * (a + e), a + 0 * (a + e), 4 * (a + e) - 4 * a] = L a e
  have e4 : 4 * (a + e) - 4 * a = 4 * e := by
    rw [show 4 * (a + e) = 4 * e + 4 * a by lib_nat]; exact ModHand.add_sub' _ _
  rw [e4, show a + 3 * (a + e) = 4 * a + 3 * e by lib_nat, show a + 2 * (a + e) = 3 * a + 2 * e by lib_nat,
    show a + 1 * (a + e) = 2 * a + e by lib_nat, show a + 0 * (a + e) = a by lib_nat]
  rfl

/-- **Corollary (G612 for q = 4).** If k = a + e is neither even nor a multiple of 3 (e.g. k prime ≥ 5), the q = 4
    orbit character is indecomposable for every a. -/
theorem q4_coprime6 (a e : Nat) (ha : 0 < a) (he : 0 < e) (h2 : ∀ j, a + e ≠ j + j) (h3 : ∀ j, a + e ≠ 3 * j) :
    indec (4 * a + 4 * e) (L a e) = true := by
  cases hi : indec (4 * a + 4 * e) (L a e) with
  | true => rfl
  | false =>
    cases q4_converse a e ha he hi with
    | inl h => exact absurd (by rw [h]) (h2 e)
    | inr h => cases h with
      | inl h => exact absurd (by rw [h]; lib_nat) (h3 a)
      | inr h => exact absurd (by rw [h]; lib_nat) (h3 e)

end Q4Conv

#print axioms Q4Conv.pair_cases
#print axioms Q4Conv.single_case
#print axioms Q4Conv.splits_props
#print axioms Q4Conv.small_part
#print axioms Q4Conv.mem_bounds
#print axioms Q4Conv.m_form
#print axioms Q4Conv.q4_converse
#print axioms Q4Conv.L_eq
#print axioms Q4Conv.q4_coprime6
