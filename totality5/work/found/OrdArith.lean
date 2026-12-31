/-
  T124 (b), part 1. found/OrdArith — arithmetic of the notations below ε₀
  (found/Ordinal): transitivity of the order, ordinal addition on Cantor
  normal forms, its preservation of normal forms, strict monotonicity in the
  right argument, and the bounds used by cut elimination (ω^a + ω^a < ω^b for
  a < b).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Ordinal

namespace Found

namespace Ord

theorem cmpN_trans_lt : (a b c : Nat) → cmpN a b = .lt → cmpN b c = .lt → cmpN a c = .lt
  | 0, 0, _, h, _ => C3.noConfusion h
  | 0, _ + 1, 0, _, h => C3.noConfusion h
  | 0, _ + 1, _ + 1, _, _ => rfl
  | _ + 1, 0, _, h, _ => C3.noConfusion h
  | _ + 1, _ + 1, 0, _, h => C3.noConfusion h
  | a + 1, b + 1, c + 1, h1, h2 => cmpN_trans_lt a b c h1 h2

theorem cmpN_eq_lt {a b c : Nat} (h1 : cmpN a b = .eq) (h2 : cmpN b c = .lt) : cmpN a c = .lt := by
  rw [cmpN_eq a b h1]; exact h2

theorem cmpN_lt_eq {a b c : Nat} (h1 : cmpN a b = .lt) (h2 : cmpN b c = .eq) : cmpN a c = .lt := by
  rw [← cmpN_eq b c h2]; exact h1

theorem cmpN_of_lt : {m k : Nat} → m < k → cmpN m k = .lt
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, k + 1, h => cmpN_of_lt (m := m) (k := k) (Nat.lt_of_succ_lt_succ h)

theorem lt_of_exp {a a' : ON} {n n' : Nat} {b b' : ON} (h : Lt a a') : Lt (.oadd a n b) (.oadd a' n' b') := by
  show (match cmp a a' with
    | .lt => .lt | .gt => .gt
    | .eq => match cmpN n n' with | .lt => .lt | .gt => .gt | .eq => cmp b b') = C3.lt
  have h' : cmp a a' = .lt := h
  rw [h']

theorem lt_of_coef {a : ON} {n n' : Nat} {b b' : ON} (h : n < n') : Lt (.oadd a n b) (.oadd a n' b') := by
  show (match cmp a a with
    | .lt => .lt | .gt => .gt
    | .eq => match cmpN n n' with | .lt => .lt | .gt => .gt | .eq => cmp b b') = C3.lt
  rw [cmp_refl, cmpN_of_lt h]

theorem lt_of_tail {a : ON} {n : Nat} {b b' : ON} (h : Lt b b') : Lt (.oadd a n b) (.oadd a n b') := by
  show (match cmp a a with
    | .lt => .lt | .gt => .gt
    | .eq => match cmpN n n with | .lt => .lt | .gt => .gt | .eq => cmp b b') = C3.lt
  rw [cmp_refl, cmpN_refl]
  exact h

/-- transitivity of the order on all notations -/
theorem lt_trans : (x y z : ON) → Lt x y → Lt y z → Lt x z
  | .zero, .zero, _, h, _ => C3.noConfusion h
  | .zero, .oadd _ _ _, .zero, _, h => C3.noConfusion h
  | .zero, .oadd _ _ _, .oadd _ _ _, _, _ => rfl
  | .oadd _ _ _, .zero, _, h, _ => C3.noConfusion h
  | .oadd _ _ _, .oadd _ _ _, .zero, _, h => C3.noConfusion h
  | .oadd a n b, .oadd a' n' b', .oadd a'' n'' b'', h1, h2 => by
    rcases lt_oadd_inv h1 with ha | ⟨e1, hn⟩ | ⟨e1, e2, hb⟩
    · rcases lt_oadd_inv h2 with ha' | ⟨e, _⟩ | ⟨e, _, _⟩
      · exact lt_of_exp (lt_trans a a' a'' ha ha')
      · subst e; exact lt_of_exp ha
      · subst e; exact lt_of_exp ha
    · subst e1
      rcases lt_oadd_inv h2 with ha' | ⟨e, hn'⟩ | ⟨e, en, _⟩
      · exact lt_of_exp ha'
      · subst e; exact lt_of_coef (Nat.lt_trans hn hn')
      · subst e; subst en; exact lt_of_coef hn
    · subst e1 e2
      rcases lt_oadd_inv h2 with ha' | ⟨e, hn'⟩ | ⟨e, en, hb'⟩
      · exact lt_of_exp ha'
      · subst e; exact lt_of_coef hn'
      · subst e; subst en; exact lt_of_tail (lt_trans b b' b'' hb hb')

/-! ## ordinal addition on Cantor normal forms -/

def add : ON → ON → ON
  | .zero, y => y
  | .oadd a n b, .zero => .oadd a n b
  | .oadd a n b, .oadd a' n' b' => match cmp a a' with
    | .lt => .oadd a' n' b'
    | .eq => .oadd a (n + n' + 1) b'
    | .gt => .oadd a n (add b (.oadd a' n' b'))

theorem add_eq_lt {a n b a' n' b'} (h : cmp a a' = .lt) : add (.oadd a n b) (.oadd a' n' b') = .oadd a' n' b' := by
  show (match cmp a a' with
    | .lt => ON.oadd a' n' b' | .eq => .oadd a (n + n' + 1) b' | .gt => .oadd a n (add b (.oadd a' n' b'))) = _
  rw [h]
theorem add_eq_eq {a n b a' n' b'} (h : cmp a a' = .eq) : add (.oadd a n b) (.oadd a' n' b') = .oadd a (n + n' + 1) b' := by
  show (match cmp a a' with
    | .lt => ON.oadd a' n' b' | .eq => .oadd a (n + n' + 1) b' | .gt => .oadd a n (add b (.oadd a' n' b'))) = _
  rw [h]
theorem add_eq_gt {a n b a' n' b'} (h : cmp a a' = .gt) :
    add (.oadd a n b) (.oadd a' n' b') = .oadd a n (add b (.oadd a' n' b')) := by
  show (match cmp a a' with
    | .lt => ON.oadd a' n' b' | .eq => .oadd a (n + n' + 1) b' | .gt => .oadd a n (add b (.oadd a' n' b'))) = _
  rw [h]

theorem gt_iff {a b : ON} (h : cmp a b = .gt) : Lt b a := by
  unfold Lt; rw [cmp_swap, h]; rfl

/-- x < x + y for y ≠ 0 -/
theorem lt_add_pos : (x : ON) → (a' : ON) → (n' : Nat) → (b' : ON) → Lt x (add x (.oadd a' n' b'))
  | .zero, _, _, _ => rfl
  | .oadd a n b, a', n', b' => by
    cases h : cmp a a' with
    | lt => rw [add_eq_lt h]; exact lt_of_exp h
    | eq => rw [add_eq_eq h]; exact lt_of_coef (Nat.lt_succ_of_le (Nat.le_add_right n n'))
    | gt => rw [add_eq_gt h]; exact lt_of_tail (lt_add_pos b a' n' b')

/-- ordinal addition is strictly monotone in its right argument -/
theorem add_mono : (x y y' : ON) → Lt y y' → Lt (add x y) (add x y')
  | .zero, _, _, h => h
  | .oadd a n b, .zero, .zero, h => absurd h (lt_irrefl _)
  | .oadd a n b, .zero, .oadd a2 n2 b2, _ => lt_add_pos _ a2 n2 b2
  | .oadd a n b, .oadd _ _ _, .zero, h => C3.noConfusion h
  | .oadd a n b, .oadd a1 n1 b1, .oadd a2 n2 b2, h => by
    have hy := lt_oadd_inv h
    cases h1 : cmp a a1 with
    | lt =>
      -- a < a1 ≤ a2
      have ha2 : Lt a a2 := by
        rcases hy with h' | ⟨e, _⟩ | ⟨e, _, _⟩
        · exact lt_trans _ _ _ h1 h'
        · rw [← e]; exact h1
        · rw [← e]; exact h1
      rw [add_eq_lt h1, add_eq_lt ha2]; exact h
    | eq =>
      have e1 := cmp_eq _ _ h1
      subst e1
      rcases hy with h' | ⟨e, hn⟩ | ⟨e, en, hb⟩
      · rw [add_eq_eq h1, add_eq_lt h']; exact lt_of_exp h'
      · subst e; rw [add_eq_eq h1, add_eq_eq h1]
        exact lt_of_coef (Nat.succ_lt_succ (Nat.add_lt_add_left hn n))
      · subst e; subst en; rw [add_eq_eq h1, add_eq_eq h1]; exact lt_of_tail hb
    | gt =>
      rw [add_eq_gt h1]
      cases h2 : cmp a a2 with
      | lt => rw [add_eq_lt h2]; exact lt_of_exp h2
      | eq =>
        have e2 := cmp_eq _ _ h2
        rw [add_eq_eq h2]
        exact lt_of_coef (Nat.lt_succ_of_le (Nat.le_add_right n n2))
      | gt => rw [add_eq_gt h2]; exact lt_of_tail (add_mono b _ _ h)

/-- the cut-elimination bound: ω^c + ω^d < ω^e when c, d < e -/
theorem omega_add_lt {c d e : ON} (hc : Lt c e) (hd : Lt d e) :
    Lt (add (.oadd c 0 .zero) (.oadd d 0 .zero)) (.oadd e 0 .zero) := by
  cases h : cmp c d with
  | lt => rw [add_eq_lt h]; exact lt_of_exp hd
  | eq => rw [add_eq_eq h]; exact lt_of_exp hc
  | gt => rw [add_eq_gt h]; exact lt_of_exp hc

end Ord

end Found

#print axioms Found.Ord.lt_trans
#print axioms Found.Ord.lt_add_pos
#print axioms Found.Ord.add_mono
#print axioms Found.Ord.omega_add_lt
#print axioms Found.Ord.cmpN_trans_lt
#print axioms Found.Ord.cmpN_eq_lt
#print axioms Found.Ord.cmpN_lt_eq
#print axioms Found.Ord.cmpN_of_lt
#print axioms Found.Ord.lt_of_exp
#print axioms Found.Ord.lt_of_coef
#print axioms Found.Ord.lt_of_tail
#print axioms Found.Ord.add_eq_lt
#print axioms Found.Ord.add_eq_eq
#print axioms Found.Ord.add_eq_gt
#print axioms Found.Ord.gt_iff
