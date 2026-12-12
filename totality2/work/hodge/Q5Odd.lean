/-
  hodge/Q5Odd.lean — T41 cycle 965 (goal G612, q = 5): for odd k every q = 5 orbit character is indecomposable.
  Write k = a + e (0 < a, 0 < e), m = 5k. The character is
    c = [a, 2a + e, 3a + 2e, 4a + 3e, 5a + 4e, 5e]      (= QFam(5, a + e, a))
  For odd m a balanced character has even length (t = 1 and OddLength.odd_len), so a split of the length-6 c is
  2 + 4 and has a balanced pair, i.e. two entries summing to m (PairIff.pair_iff). The 36 ordered pairs give, by
  linear arithmetic in a, e, only a = e, e = 3a or a = 3e — each makes k = a + e even. Hence for all odd k (in
  particular every prime k > 5) and all 0 < a < k, QFam(5, k, a) is indecomposable (computed: odd k < 30).

  Lean 4 core plus hodge/Q4Conv (splits_props, all_false, big, small), hodge/PairIff, hodge/OddLength,
  hodge/APPairIrrGen (units_one), hodge/Unscale (mul_cancel), hodge/BalAppend (add_cancel).
-/
import hodge.Q4Conv
import hodge.APPairIrrGen
import hodge.OddLength

namespace Q5Odd
open Indecomp Q4Conv

def L (a e : Nat) : List Nat := [1 * a + 0 * e, 2 * a + 1 * e, 3 * a + 2 * e, 4 * a + 3 * e, 5 * a + 4 * e, 0 * a + 5 * e]

/-- for odd m = n + 2 a balanced list has even length (the unit t = 1) -/
theorem even_parts (n j : Nat) (hm : n + 2 = j + j + 1) (A : List Nat) (hb : bal (n + 2) A = true) :
    ∃ q, A.length = q + q := by
  have g := APPairIrrGen.units_one n (fun t => Nat.beq (tsum (n + 2) t A + tsum (n + 2) t A) (A.length * (n + 2))) hb
  have e := Nat.eq_of_beq_eq_true g
  rw [hm] at e
  exact OddLength.odd_len j _ _ e

theorem small_part6 (n j : Nat) (hm : n + 2 = j + j + 1) (c : List Nat) (hl : c.length = 6)
    (h : indec (n + 2) c = false) : ∃ x y, bal (n + 2) [x, y] = true ∧ x ∈ c ∧ y ∈ c := by
  cases all_false _ (splits c) h with
  | intro sp hsp =>
    have hp := splits_props c sp.1 sp.2 hsp.1
    have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal (n + 2) sp.1 && bal (n + 2) sp.2)) = false := hsp.2
    cases h1 : sp.1.isEmpty with
    | true => rw [h1] at hf; exact nomatch hf
    | false => cases h2 : sp.2.isEmpty with
      | true => rw [h1, h2] at hf; exact nomatch hf
      | false =>
        cases hA : bal (n + 2) sp.1 with
        | false => rw [h1, h2, hA] at hf; exact nomatch hf
        | true => cases hB : bal (n + 2) sp.2 with
          | false => rw [h1, h2, hA, hB] at hf; exact nomatch hf
          | true =>
            have hsum := hp.1
            rw [hl] at hsum
            have evA := even_parts n j hm _ hA
            have evB := even_parts n j hm _ hB
            cases hA1 : sp.1 with
            | nil => rw [hA1] at h1; exact nomatch h1
            | cons x1 t1 => cases t1 with
              | nil =>
                rw [hA1] at evA
                have ⟨q, hq⟩ := evA
                exact absurd hq.symm (OddLength.even_ne_odd q 0)
              | cons x2 t2 => cases t2 with
                | nil => exact ⟨x1, x2, by rw [← hA1]; exact hA, hp.2.1 x1 (by rw [hA1]; exact List.Mem.head _),
                    hp.2.1 x2 (by rw [hA1]; exact List.Mem.tail _ (List.Mem.head _))⟩
                | cons x3 t3 => cases t3 with
                  | nil =>
                    rw [hA1] at evA
                    have ⟨q, hq⟩ := evA
                    exact absurd hq.symm (OddLength.even_ne_odd q 1)
                  | cons x4 t4 =>
                    cases hB1 : sp.2 with
                    | nil => rw [hB1] at h2; exact nomatch h2
                    | cons y1 u1 => cases u1 with
                      | nil =>
                        rw [hB1] at evB
                        have ⟨q, hq⟩ := evB
                        exact absurd hq.symm (OddLength.even_ne_odd q 0)
                      | cons y2 u2 => cases u2 with
                        | nil => exact ⟨y1, y2, by rw [← hB1]; exact hB, hp.2.2 y1 (by rw [hB1]; exact List.Mem.head _),
                            hp.2.2 y2 (by rw [hB1]; exact List.Mem.tail _ (List.Mem.head _))⟩
                        | cons y3 u3 =>
                          rw [hA1, hB1] at hsum
                          have : t4.length + 4 + (u3.length + 3) = 6 := hsum
                          have h7 : 7 ≤ t4.length + 4 + (u3.length + 3) :=
                            Nat.add_le_add (Nat.le_add_left 4 _) (Nat.le_add_left 3 _)
                          rw [this] at h7
                          exact absurd h7 (Nat.not_le_of_lt (Nat.lt_succ_self 6))

theorem mem6 {x v0 v1 v2 v3 v4 v5 : Nat} (h : x ∈ [v0, v1, v2, v3, v4, v5]) :
    x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4 ∨ x = v5 := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => cases h with
    | head => exact Or.inr (Or.inl rfl)
    | tail _ h => cases h with
      | head => exact Or.inr (Or.inr (Or.inl rfl))
      | tail _ h => cases h with
        | head => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | tail _ h => cases h with
          | head => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | tail _ h => cases h with
            | head => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            | tail _ h => exact nomatch h

theorem r11 (a e : Nat) (h : 1 * a = 1 * e) : a = e ∨ e = 3 * a ∨ a = 3 * e := by
  rw [Nat.one_mul, Nat.one_mul] at h; exact Or.inl h
theorem r13 (a e : Nat) (h : 1 * a = 3 * e) : a = e ∨ e = 3 * a ∨ a = 3 * e := by
  rw [Nat.one_mul] at h; exact Or.inr (Or.inr h)
theorem r31 (a e : Nat) (h : 3 * a = 1 * e) : a = e ∨ e = 3 * a ∨ a = 3 * e := by
  rw [Nat.one_mul] at h; exact Or.inr (Or.inl h.symm)
theorem r22 (a e : Nat) (h : 2 * a = 2 * e) : a = e ∨ e = 3 * a ∨ a = 3 * e :=
  Or.inl (Unscale.mul_cancel 2 a e (Nat.succ_pos 1) h)
theorem r55 (a e : Nat) (h : 5 * a = 5 * e) : a = e ∨ e = 3 * a ∨ a = 3 * e :=
  Or.inl (Unscale.mul_cancel 5 a e (Nat.succ_pos 4) h)

theorem pair_cases (a e x y : Nat) (ha : 0 < a) (he : 0 < e) (hx : x ∈ L a e) (hy : y ∈ L a e)
    (h : x + y = 5 * a + 5 * e) : a = e ∨ e = 3 * a ∨ a = 3 * e := by
  rcases mem6 hx with hx | hx | hx | hx | hx | hx <;> rcases mem6 hy with hy | hy | hy | hy | hy | hy <;> rw [hx, hy] at h
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((1 * a + 0 * e) + (1 * a + 0 * e)) + (3 * a + 5 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((1 * a + 0 * e) + (2 * a + 1 * e)) + (2 * a + 4 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((1 * a + 0 * e) + (3 * a + 2 * e)) + (1 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((1 * a + 0 * e) + (4 * a + 3 * e)) + (0 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) he) (Nat.le_add_left _ _)))
  · have h2 : (5 * a + 5 * e) + 1 * a = (5 * a + 5 * e) + 1 * e := by rw [show (5 * a + 5 * e) + 1 * e = ((1 * a + 0 * e) + (5 * a + 4 * e)) + 1 * e by rw [h], show ((1 * a + 0 * e) + (5 * a + 4 * e)) + 1 * e = (5 * a + 5 * e) + 1 * a by lib_nat]
    exact r11 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((1 * a + 0 * e) + (0 * a + 5 * e)) + (4 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((2 * a + 1 * e) + (1 * a + 0 * e)) + (2 * a + 4 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((2 * a + 1 * e) + (2 * a + 1 * e)) + (1 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((2 * a + 1 * e) + (3 * a + 2 * e)) + (0 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) he) (Nat.le_add_left _ _)))
  · have h2 : (5 * a + 5 * e) + 1 * a = (5 * a + 5 * e) + 1 * e := by rw [show (5 * a + 5 * e) + 1 * e = ((2 * a + 1 * e) + (4 * a + 3 * e)) + 1 * e by rw [h], show ((2 * a + 1 * e) + (4 * a + 3 * e)) + 1 * e = (5 * a + 5 * e) + 1 * a by lib_nat]
    exact r11 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (big _ _ _ (by lib_nat : (2 * a + 1 * e) + (5 * a + 4 * e) = (5 * a + 5 * e) + (2 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · have h2 : (5 * a + 5 * e) + 3 * a = (5 * a + 5 * e) + 1 * e := by rw [show (5 * a + 5 * e) + 3 * a = ((2 * a + 1 * e) + (0 * a + 5 * e)) + 3 * a by rw [h], show ((2 * a + 1 * e) + (0 * a + 5 * e)) + 3 * a = (5 * a + 5 * e) + 1 * e by lib_nat]
    exact r31 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((3 * a + 2 * e) + (1 * a + 0 * e)) + (1 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) ha) (Nat.le_add_right _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((3 * a + 2 * e) + (2 * a + 1 * e)) + (0 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) he) (Nat.le_add_left _ _)))
  · have h2 : (5 * a + 5 * e) + 1 * a = (5 * a + 5 * e) + 1 * e := by rw [show (5 * a + 5 * e) + 1 * e = ((3 * a + 2 * e) + (3 * a + 2 * e)) + 1 * e by rw [h], show ((3 * a + 2 * e) + (3 * a + 2 * e)) + 1 * e = (5 * a + 5 * e) + 1 * a by lib_nat]
    exact r11 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (big _ _ _ (by lib_nat : (3 * a + 2 * e) + (4 * a + 3 * e) = (5 * a + 5 * e) + (2 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (3 * a + 2 * e) + (5 * a + 4 * e) = (5 * a + 5 * e) + (3 * a + 1 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · have h2 : (5 * a + 5 * e) + 2 * a = (5 * a + 5 * e) + 2 * e := by rw [show (5 * a + 5 * e) + 2 * a = ((3 * a + 2 * e) + (0 * a + 5 * e)) + 2 * a by rw [h], show ((3 * a + 2 * e) + (0 * a + 5 * e)) + 2 * a = (5 * a + 5 * e) + 2 * e by lib_nat]
    exact r22 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((4 * a + 3 * e) + (1 * a + 0 * e)) + (0 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) he) (Nat.le_add_left _ _)))
  · have h2 : (5 * a + 5 * e) + 1 * a = (5 * a + 5 * e) + 1 * e := by rw [show (5 * a + 5 * e) + 1 * e = ((4 * a + 3 * e) + (2 * a + 1 * e)) + 1 * e by rw [h], show ((4 * a + 3 * e) + (2 * a + 1 * e)) + 1 * e = (5 * a + 5 * e) + 1 * a by lib_nat]
    exact r11 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (big _ _ _ (by lib_nat : (4 * a + 3 * e) + (3 * a + 2 * e) = (5 * a + 5 * e) + (2 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (4 * a + 3 * e) + (4 * a + 3 * e) = (5 * a + 5 * e) + (3 * a + 1 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (4 * a + 3 * e) + (5 * a + 4 * e) = (5 * a + 5 * e) + (4 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _)))
  · have h2 : (5 * a + 5 * e) + 1 * a = (5 * a + 5 * e) + 3 * e := by rw [show (5 * a + 5 * e) + 1 * a = ((4 * a + 3 * e) + (0 * a + 5 * e)) + 1 * a by rw [h], show ((4 * a + 3 * e) + (0 * a + 5 * e)) + 1 * a = (5 * a + 5 * e) + 3 * e by lib_nat]
    exact r13 a e (BalAppend.add_cancel _ _ _ h2)
  · have h2 : (5 * a + 5 * e) + 1 * a = (5 * a + 5 * e) + 1 * e := by rw [show (5 * a + 5 * e) + 1 * e = ((5 * a + 4 * e) + (1 * a + 0 * e)) + 1 * e by rw [h], show ((5 * a + 4 * e) + (1 * a + 0 * e)) + 1 * e = (5 * a + 5 * e) + 1 * a by lib_nat]
    exact r11 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (big _ _ _ (by lib_nat : (5 * a + 4 * e) + (2 * a + 1 * e) = (5 * a + 5 * e) + (2 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (5 * a + 4 * e) + (3 * a + 2 * e) = (5 * a + 5 * e) + (3 * a + 1 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (5 * a + 4 * e) + (4 * a + 3 * e) = (5 * a + 5 * e) + (4 * a + 2 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (5 * a + 4 * e) + (5 * a + 4 * e) = (5 * a + 5 * e) + (5 * a + 3 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 4) ha) (Nat.le_add_right _ _)))
  · exact absurd h (big _ _ _ (by lib_nat : (5 * a + 4 * e) + (0 * a + 5 * e) = (5 * a + 5 * e) + (0 * a + 4 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) he) (Nat.le_add_left _ _)))
  · exact absurd h (small _ _ _ (by lib_nat : 5 * a + 5 * e = ((0 * a + 5 * e) + (1 * a + 0 * e)) + (4 * a + 0 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _)))
  · have h2 : (5 * a + 5 * e) + 3 * a = (5 * a + 5 * e) + 1 * e := by rw [show (5 * a + 5 * e) + 3 * a = ((0 * a + 5 * e) + (2 * a + 1 * e)) + 3 * a by rw [h], show ((0 * a + 5 * e) + (2 * a + 1 * e)) + 3 * a = (5 * a + 5 * e) + 1 * e by lib_nat]
    exact r31 a e (BalAppend.add_cancel _ _ _ h2)
  · have h2 : (5 * a + 5 * e) + 2 * a = (5 * a + 5 * e) + 2 * e := by rw [show (5 * a + 5 * e) + 2 * a = ((0 * a + 5 * e) + (3 * a + 2 * e)) + 2 * a by rw [h], show ((0 * a + 5 * e) + (3 * a + 2 * e)) + 2 * a = (5 * a + 5 * e) + 2 * e by lib_nat]
    exact r22 a e (BalAppend.add_cancel _ _ _ h2)
  · have h2 : (5 * a + 5 * e) + 1 * a = (5 * a + 5 * e) + 3 * e := by rw [show (5 * a + 5 * e) + 1 * a = ((0 * a + 5 * e) + (4 * a + 3 * e)) + 1 * a by rw [h], show ((0 * a + 5 * e) + (4 * a + 3 * e)) + 1 * a = (5 * a + 5 * e) + 3 * e by lib_nat]
    exact r13 a e (BalAppend.add_cancel _ _ _ h2)
  · exact absurd h (big _ _ _ (by lib_nat : (0 * a + 5 * e) + (5 * a + 4 * e) = (5 * a + 5 * e) + (0 * a + 4 * e)) (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) he) (Nat.le_add_left _ _)))
  · have h2 : (5 * a + 5 * e) + 5 * a = (5 * a + 5 * e) + 5 * e := by rw [show (5 * a + 5 * e) + 5 * a = ((0 * a + 5 * e) + (0 * a + 5 * e)) + 5 * a by rw [h], show ((0 * a + 5 * e) + (0 * a + 5 * e)) + 5 * a = (5 * a + 5 * e) + 5 * e by lib_nat]
    exact r55 a e (BalAppend.add_cancel _ _ _ h2)

theorem mem_bounds6 (a e x : Nat) (ha : 0 < a) (he : 0 < e) (hx : x ∈ L a e) : 0 < x ∧ x < 5 * a + 5 * e := by
  rcases mem6 hx with h | h | h | h | h | h <;> rw [h]
  · refine ⟨(Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) ha) (Nat.le_add_right _ _)), ?_⟩
    rw [show 5 * a + 5 * e = (1 * a + 0 * e) + (4 * a + 5 * e) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _))
  · refine ⟨(Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _)), ?_⟩
    rw [show 5 * a + 5 * e = (2 * a + 1 * e) + (3 * a + 4 * e) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _))
  · refine ⟨(Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) ha) (Nat.le_add_right _ _)), ?_⟩
    rw [show 5 * a + 5 * e = (3 * a + 2 * e) + (2 * a + 3 * e) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 1) ha) (Nat.le_add_right _ _))
  · refine ⟨(Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) ha) (Nat.le_add_right _ _)), ?_⟩
    rw [show 5 * a + 5 * e = (4 * a + 3 * e) + (1 * a + 2 * e) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) ha) (Nat.le_add_right _ _))
  · refine ⟨(Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 4) ha) (Nat.le_add_right _ _)), ?_⟩
    rw [show 5 * a + 5 * e = (5 * a + 4 * e) + (0 * a + 1 * e) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 0) he) (Nat.le_add_left _ _))
  · refine ⟨(Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 4) he) (Nat.le_add_left _ _)), ?_⟩
    rw [show 5 * a + 5 * e = (0 * a + 5 * e) + (5 * a + 0 * e) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 4) ha) (Nat.le_add_right _ _))

/-- G612 for q = 5: QFam(5, k, a) is indecomposable for every odd k = a + e -/
theorem q5_odd (a e h : Nat) (ha : 0 < a) (he : 0 < e) (hk : a + e = h + h + 1) : indec (5 * a + 5 * e) (L a e) = true := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a' =>
    have hm : 5 * (a' + 1) + 5 * e = (5 * a' + 5 * e + 3) + 2 := by lib_nat
    have hodd : (5 * a' + 5 * e + 3) + 2 = (5 * h + 2) + (5 * h + 2) + 1 := by
      rw [← hm, show 5 * (a' + 1) + 5 * e = 5 * ((a' + 1) + e) by lib_nat, hk]; lib_nat
    cases hi : indec (5 * (a' + 1) + 5 * e) (L (a' + 1) e) with
    | true => rfl
    | false =>
      rw [hm] at hi
      have ⟨x, y, hb, hx, hy⟩ := small_part6 _ _ hodd (L (a' + 1) e) rfl hi
      have bx := mem_bounds6 _ _ _ ha he hx
      have by' := mem_bounds6 _ _ _ ha he hy
      rw [hm] at bx by'
      have hs := (PairIff.pair_iff _ x y bx.1 by'.1 bx.2 by'.2).mp hb
      rw [← hm] at hs
      rcases pair_cases _ _ _ _ ha he hx hy hs with r | r | r
      · rw [r] at hk; exact absurd hk (OddLength.even_ne_odd e h)
      · rw [r] at hk
        have : (a' + 1) + 3 * (a' + 1) = ((a' + 1) + (a' + 1)) + ((a' + 1) + (a' + 1)) := by lib_nat
        rw [this] at hk; exact absurd hk (OddLength.even_ne_odd _ h)
      · rw [r] at hk
        have : 3 * e + e = (e + e) + (e + e) := by lib_nat
        rw [this] at hk; exact absurd hk (OddLength.even_ne_odd _ h)

end Q5Odd

#print axioms Q5Odd.even_parts
#print axioms Q5Odd.small_part6
#print axioms Q5Odd.pair_cases
#print axioms Q5Odd.mem_bounds6
#print axioms Q5Odd.q5_odd
