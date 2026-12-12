/-
  hodge/QOddPair.lean — T41 cycle 1003 (goal G612, all odd q): for odd q ≥ 3 and a prime k > q (any 0 < a < k) no
  two entries of the orbit character QFam(q, k, a) = [a + i k (i < q), L],  L = q(k − a),  sum to m = q k:
    entry_entry   (a + i k) + (a + j k) ≠ q k          (k odd; any i, j)
    entry_last    (a + i k) + L ≠ q k                   (k prime > q; i < q)
    last_last     L + L ≠ q k                           (k odd)
  So no balanced pair (PairIff) and, m being odd, no balanced part of odd length (OddLength): every decomposition of
  QFam(q, k, a) splits into balanced parts of even length ≥ 4. For q = 5 this finishes the proof (Q5Odd); for q ≥ 7
  the remaining case is pair-free balanced parts of length ≥ 4 (G612b).

  Lean 4 core plus lib/Gcd (euclid_prime), hodge/OddLength (even_ne_odd), hodge/BalAppend (add_cancel),
  hodge/Unscale (mul_cancel), lib/Semi (lib_nat).
-/
import lib.Gcd
import hodge.OddLength
import hodge.BalAppend
import hodge.Unscale

namespace QOddPair

theorem not_dvd_small {k x : Nat} (hx : 0 < x) (hxk : x < k) (h : k ∣ x) : False := by
  cases h with
  | intro c hc =>
    cases c with
    | zero => rw [Nat.mul_zero] at hc; rw [hc] at hx; exact Nat.lt_irrefl 0 hx
    | succ c =>
      have : k ≤ x := by rw [hc, Nat.mul_succ]; exact Nat.le_add_left _ _
      exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le hxk this)

theorem entry_entry (q k a i j h : Nat) (ha : 0 < a) (hak : a < k) (hodd : k = h + h + 1) : (a + i * k) + (a + j * k) ≠ q * k := by
  intro e
  have e1 : (a + a) + (i + j) * k = q * k := by rw [← e]; lib_nat
  cases Nat.lt_or_ge (i + j) q with
  | inr hge =>
    -- (a + a) + (i + j) k ≥ (a + a) + q k > q k
    have : q * k ≤ (i + j) * k := Nat.mul_le_mul_right k hge
    have h2 : q * k < (a + a) + (i + j) * k :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.add_pos_left ha a)) (Nat.add_le_add_left this _)
    rw [e1] at h2; exact Nat.lt_irrefl _ h2
  | inl hlt =>
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
    | inl eq =>
      -- i + j + 1 = q: (a + a) + (i + j) k = (i + j) k + k ⇒ a + a = k
      rw [← eq] at e1
      have e2 : (i + j) * k + (a + a) = (i + j) * k + k := by rw [Nat.add_comm, e1, Nat.succ_mul]
      have e3 := BalAppend.add_cancel _ _ _ e2
      rw [hodd] at e3
      exact OddLength.even_ne_odd a h e3
    | inr lt2 =>
      -- i + j + 2 ≤ q: (a + a) + (i + j) k < (i + j + 2) k ≤ q k
      have h3 : (a + a) + (i + j) * k < (i + j + 2) * k := by
        rw [show (i + j + 2) * k = (k + k) + (i + j) * k by rw [Nat.succ_mul, Nat.succ_mul]; lib_nat]
        exact Nat.add_lt_add_right (Nat.add_lt_add hak hak) _
      have h4 : (i + j + 2) * k ≤ q * k := Nat.mul_le_mul_right k lt2
      have h5 := Nat.lt_of_lt_of_le h3 h4
      rw [e1] at h5; exact Nat.lt_irrefl _ h5

theorem entry_last (q k a i L : Nat) (ha : 0 < a) (hak : a < k) (hi : i < q) (hq : 2 ≤ q) (hqk : q < k)
    (hp : ∀ d, d ∣ k → d = 1 ∨ d = k) (hL : L + q * a = q * k) : (a + i * k) + L ≠ q * k := by
  intro e
  -- a + i k + L = L + q a  ⇒  a + i k = q a
  have e1 : L + (a + i * k) = L + q * a := by rw [Nat.add_comm, e, hL]
  have e2 := BalAppend.add_cancel _ _ _ e1
  -- q = q' + 1: a + i k = q' a + a ⇒ i k = q' a
  cases q with
  | zero => exact absurd hq (Nat.not_succ_le_zero 1)
  | succ q' =>
    have e3 : a + i * k = a + q' * a := by rw [e2, Nat.succ_mul, Nat.add_comm]
    have e4 := BalAppend.add_cancel _ _ _ e3
    -- k ∣ q' · a
    have hd : k ∣ q' * a := ⟨i, by rw [← e4, Nat.mul_comm]⟩
    cases LibGcd.euclid_prime hp hd with
    | inl h1 =>
      have hq'0 : 0 < q' := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_of_succ_le_succ hq)
      exact not_dvd_small hq'0 (Nat.lt_trans (Nat.lt_succ_self q') hqk) h1
    | inr h2 => exact not_dvd_small ha hak h2

theorem last_last (q k a L h : Nat) (hq : 0 < q) (hodd : k = h + h + 1) (hL : L + q * a = q * k) : L + L ≠ q * k := by
  intro e
  have e1 : L + L = L + q * a := by rw [e, hL]
  have e2 := BalAppend.add_cancel _ _ _ e1
  -- q a + q a = q k ⇒ q (a + a) = q k ⇒ a + a = k
  have e3 : q * (a + a) = q * k := by rw [← e, e2]; lib_nat
  have e4 := Unscale.mul_cancel q _ _ hq e3
  rw [hodd] at e4
  exact OddLength.even_ne_odd a h e4

end QOddPair

#print axioms QOddPair.entry_entry
#print axioms QOddPair.entry_last
#print axioms QOddPair.last_last
