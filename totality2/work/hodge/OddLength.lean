/-
  hodge/OddLength.lean — T41 cycle 174: for odd m every balanced list has even length.

  Lean 4 core plus lib/Semi. If 2T = L·m with m odd, then L is even (parity, by hand: no Nat.mod lemmas).
    par          every L is q + q or q + q + 1
    even_ne_odd  a + a ≠ b + b + 1
    odd_len      m = 2j + 1, T + T = L·m  ⇒  ∃ q, L = q + q
  Applied at the twist t = 1 (2T₁(A) = |A|·m): for odd m no balanced list — no block of a Hodge character — has
  odd length. The odd-length blocks of the m = 62, 70 characters (the entry m/2 and the balanced 5-lists,
  Indecomp2) can only occur for even m.
-/
import lib.Semi

namespace OddLength

theorem par : ∀ L : Nat, (∃ q, L = q + q) ∨ (∃ q, L = q + q + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | L + 1 => match par L with
    | Or.inl ⟨q, h⟩ => Or.inr ⟨q, by rw [h]⟩
    | Or.inr ⟨q, h⟩ => Or.inl ⟨q + 1, by rw [h]; lib_nat⟩

theorem even_ne_odd : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, 0, h => Nat.noConfusion h
  | 0, b + 1, h => Nat.noConfusion h
  | a + 1, 0, h => by
      have h' : Nat.succ (Nat.succ (a + a)) = Nat.succ 0 := by
        rw [show Nat.succ (Nat.succ (a + a)) = a + 1 + (a + 1) by lib_nat]; exact h
      exact Nat.noConfusion (Nat.succ.inj h')
  | a + 1, b + 1, h => by
      have h' : Nat.succ (Nat.succ (a + a)) = Nat.succ (Nat.succ (b + b + 1)) := by
        rw [show Nat.succ (Nat.succ (a + a)) = a + 1 + (a + 1) by lib_nat,
            show Nat.succ (Nat.succ (b + b + 1)) = b + 1 + (b + 1) + 1 by lib_nat]; exact h
      exact even_ne_odd a b (Nat.succ.inj (Nat.succ.inj h'))

/-- **Odd m forces even length.** -/
theorem odd_len (j T L : Nat) (h : T + T = L * (j + j + 1)) : ∃ q, L = q + q :=
  match par L with
  | Or.inl e => e
  | Or.inr ⟨q, hq⟩ => absurd (by rw [h, hq]; lib_nat : T + T = (q * (j + j + 1) + j) + (q * (j + j + 1) + j) + 1)
      (even_ne_odd T (q * (j + j + 1) + j))

end OddLength

#print axioms OddLength.par
#print axioms OddLength.even_ne_odd
#print axioms OddLength.odd_len
