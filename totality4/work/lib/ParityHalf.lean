/-
  lib/ParityHalf.lean — T46 shared library (G1421 prep): parity bookkeeping for "doubled" Nat sums.

    even_ne_odd    a + a ≠ b + b + 1   (sum form; agent1 lang/Even36 has the 2 * a form)
    half_par       ∀ e, ∃ h, e = h + h ∨ e = h + h + 1
    par_even       n = k + k,     n + 1 = s + s + e  ⇒  ∃ h, e = h + h + 1
    par_odd        n = k + k + 1, n + 1 = s + s + e  ⇒  ∃ h, e = h + h
    par_same_even  n = k + k,     n = s + s + e      ⇒  ∃ h, e = h + h
    par_same_odd   n = k + k + 1, n = s + s + e      ⇒  ∃ h, e = h + h + 1
  Used to restrict the G61 r = 3 fundamental-domain lemmas to one parity of n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibParityHalf

theorem even_ne_odd : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, _, h => Nat.noConfusion h
  | a + 1, 0, h => Nat.noConfusion (Nat.succ.inj ((by lib_nat : a + a + 1 + 1 = a + 1 + (a + 1)).trans h))
  | a + 1, b + 1, h => even_ne_odd a b (Nat.succ.inj (Nat.succ.inj
      ((by lib_nat : a + a + 1 + 1 = a + 1 + (a + 1)).trans (h.trans (by lib_nat)))))

theorem half_par : ∀ e : Nat, ∃ h, e = h + h ∨ e = h + h + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | e + 1 =>
    match half_par e with
    | ⟨h, Or.inl he⟩ => ⟨h, Or.inr (by rw [he])⟩
    | ⟨h, Or.inr he⟩ => ⟨h + 1, Or.inl (by rw [he]; lib_nat)⟩

theorem par_even (n k s e : Nat) (hn : n = k + k) (h : n + 1 = s + s + e) : ∃ t, e = t + t + 1 :=
  match half_par e with
  | ⟨t, Or.inr he⟩ => ⟨t, he⟩
  | ⟨t, Or.inl he⟩ => by
    have h1 : k + k + 1 = s + s + (t + t) := by rw [← hn, ← he]; exact h
    have h2 : (s + t) + (s + t) = k + k + 1 := (by lib_nat : (s + t) + (s + t) = s + s + (t + t)).trans h1.symm
    exact absurd h2 (even_ne_odd (s + t) k)

theorem par_odd (n k s e : Nat) (hn : n = k + k + 1) (h : n + 1 = s + s + e) : ∃ t, e = t + t :=
  match half_par e with
  | ⟨t, Or.inl he⟩ => ⟨t, he⟩
  | ⟨t, Or.inr he⟩ => by
    have h1 : k + k + 1 + 1 = s + s + (t + t + 1) := by rw [← hn, ← he]; exact h
    have h2 : (k + 1) + (k + 1) = (s + t) + (s + t) + 1 :=
      ((by lib_nat : (k + 1) + (k + 1) = k + k + 1 + 1).trans h1).trans (by lib_nat)
    exact absurd h2 (even_ne_odd (k + 1) (s + t))

theorem par_same_even (n k s e : Nat) (hn : n = k + k) (h : n = s + s + e) : ∃ t, e = t + t :=
  match half_par e with
  | ⟨t, Or.inl he⟩ => ⟨t, he⟩
  | ⟨t, Or.inr he⟩ => by
    have h1 : k + k = s + s + (t + t + 1) := by rw [← hn, ← he]; exact h
    exact absurd (h1.trans (by lib_nat)) (even_ne_odd k (s + t))

theorem par_same_odd (n k s e : Nat) (hn : n = k + k + 1) (h : n = s + s + e) : ∃ t, e = t + t + 1 :=
  match half_par e with
  | ⟨t, Or.inr he⟩ => ⟨t, he⟩
  | ⟨t, Or.inl he⟩ => by
    have h1 : k + k + 1 = s + s + (t + t) := by rw [← hn, ← he]; exact h
    have h2 : (s + t) + (s + t) = k + k + 1 := (by lib_nat : (s + t) + (s + t) = s + s + (t + t)).trans h1.symm
    exact absurd h2 (even_ne_odd (s + t) k)

end LibParityHalf

#print axioms LibParityHalf.even_ne_odd
#print axioms LibParityHalf.half_par
#print axioms LibParityHalf.par_even
#print axioms LibParityHalf.par_odd
#print axioms LibParityHalf.par_same_even
#print axioms LibParityHalf.par_same_odd
