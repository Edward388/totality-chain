/-
  lang/Inert11 — T48/T50, cycle 654: **121b's Hecke character at inert primes** p ≡ 2, 6, 7, 8, 10 (mod 11):
    en_mod11       N(a + bθ) ≡ (a + 6b)² (mod 11) (12N = (a + 6b)² + 11a²) is never a non-square mod 11
    cw11_zero      c_W(n) = 0 for n a non-square mod 11
    inert_div, factor_inert, prim_inert   p stays prime; the H11-elements of norm p^(2k) are (−p)^k
    cw11_even, cw11_odd                   c_W(p^(2k)) = W((−p)^k), c_W(p^(2k+1)) = 0
  (Port of Inert7.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckePrime11

namespace Inert11

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Euc11 Prim11 Uniq11 Prime11 HeckeMult11

variable (P : Nat)

theorem en_mod11 (z : Int × Int) (k : Int) (h : en z = 11 * k + 2 ∨ en z = 11 * k + 6 ∨ en z = 11 * k + 7 ∨ en z = 11 * k + 8 ∨ en z = 11 * k + 10) : False := by
  obtain ⟨a, b⟩ := z
  have hn : en (a, b) = a * a + a * b + 3 * (b * b) := rfl
  obtain ⟨q, r, hq, hr⟩ := GaussEuclid.rnd (a + 6 * b) 10
  have hq' : a + 6 * b = 11 * q + r := by rw [hq]; show q * 11 + r = 11 * q + r; lib_int
  have key : en (a, b) = r * r + 11 * (11 * q * q + 2 * q * r + a * a + -en (a, b)) := by
    have e12 : 12 * en (a, b) = (a + 6 * b) * (a + 6 * b) + 11 * (a * a) := by rw [hn]; lib_int
    rw [hq'] at e12
    calc en (a, b) = 12 * en (a, b) + -(11 * en (a, b)) := by lib_int
      _ = (11 * q + r) * (11 * q + r) + 11 * (a * a) + -(11 * en (a, b)) := by rw [e12]
      _ = _ := by lib_int
  generalize en (a, b) = N at key h
  generalize 11 * q * q + 2 * q * r + a * a + -N = X at key
  have cases_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = -1 ∨ r = -2 ∨ r = -3 ∨ r = -4 ∨ r = -5 := by
    cases r with
    | ofNat t =>
      match t, hr with
      | 0, _ => exact (Or.inl (rfl))
      | 1, _ => exact (Or.inr (Or.inl (rfl)))
      | 2, _ => exact (Or.inr (Or.inr (Or.inl (rfl))))
      | 3, _ => exact (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))
      | 4, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))
      | 5, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))
      | t + 6, hr' =>
        exfalso
        have : 2 * (t + 6) ≤ 11 := hr'
        rw [show 2 * (t + 6) = 2 * t + 1 + 11 by lib_nat] at this
        exact Nat.not_succ_le_self 11 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 12) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
    | negSucc t =>
      match t, hr with
      | 0, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))
      | 1, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))
      | 2, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))))
      | 3, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))))
      | 4, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))
      | t + 5, hr' =>
        exfalso
        have : 2 * (t + 6) ≤ 11 := hr'
        rw [show 2 * (t + 6) = 2 * t + 1 + 11 by lib_nat] at this
        exact Nat.not_succ_le_self 11 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 12) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
  rcases cases_r with e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at key <;> rcases h with h | h | h | h | h
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 8 1 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 2) + -(0 * 0 + 11 * X) + 9 + -(-2) + (0 * 0 + -2) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 4 5 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 6) + -(0 * 0 + 11 * X) + 5 + -(-6) + (0 * 0 + -6) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 3 6 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 7) + -(0 * 0 + 11 * X) + 4 + -(-7) + (0 * 0 + -7) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 2 7 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 8) + -(0 * 0 + 11 * X) + 3 + -(-8) + (0 * 0 + -8) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 0 9 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 10) + -(0 * 0 + 11 * X) + 1 + -(-10) + (0 * 0 + -10) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 9 0 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 2) + -(1 * 1 + 11 * X) + 10 + -(-1) + (1 * 1 + -2) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 5 4 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 6) + -(1 * 1 + 11 * X) + 6 + -(-5) + (1 * 1 + -6) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 4 5 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 7) + -(1 * 1 + 11 * X) + 5 + -(-6) + (1 * 1 + -7) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 3 6 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 8) + -(1 * 1 + 11 * X) + 4 + -(-7) + (1 * 1 + -8) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 1 8 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 10) + -(1 * 1 + 11 * X) + 2 + -(-9) + (1 * 1 + -10) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 1 8 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 2) + -(2 * 2 + 11 * X) + 2 + -(2) + (2 * 2 + -2) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 8 1 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 6) + -(2 * 2 + 11 * X) + 9 + -(-2) + (2 * 2 + -6) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 7 2 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 7) + -(2 * 2 + 11 * X) + 8 + -(-3) + (2 * 2 + -7) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 6 3 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 8) + -(2 * 2 + 11 * X) + 7 + -(-4) + (2 * 2 + -8) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 4 5 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 10) + -(2 * 2 + 11 * X) + 5 + -(-6) + (2 * 2 + -10) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 6 3 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 2) + -(3 * 3 + 11 * X) + 7 + -(7) + (3 * 3 + -2) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 2 7 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 6) + -(3 * 3 + 11 * X) + 3 + -(3) + (3 * 3 + -6) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 1 8 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 7) + -(3 * 3 + 11 * X) + 2 + -(2) + (3 * 3 + -7) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 0 9 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 8) + -(3 * 3 + 11 * X) + 1 + -(1) + (3 * 3 + -8) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 9 0 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 10) + -(3 * 3 + 11 * X) + 10 + -(-1) + (3 * 3 + -10) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 2 7 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 2) + -(4 * 4 + 11 * X) + 3 + -(14) + (4 * 4 + -2) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 9 0 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 6) + -(4 * 4 + 11 * X) + 10 + -(10) + (4 * 4 + -6) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 8 1 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 7) + -(4 * 4 + 11 * X) + 9 + -(9) + (4 * 4 + -7) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 7 2 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 8) + -(4 * 4 + 11 * X) + 8 + -(8) + (4 * 4 + -8) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 5 4 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 10) + -(4 * 4 + 11 * X) + 6 + -(6) + (4 * 4 + -10) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(2)) 0 9 (by calc (11 : Int) * (k + -X + -(2)) = (11 * k + 2) + -(5 * 5 + 11 * X) + 1 + -(23) + (5 * 5 + -2) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 7 2 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 6) + -(5 * 5 + 11 * X) + 8 + -(19) + (5 * 5 + -6) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 6 3 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 7) + -(5 * 5 + 11 * X) + 7 + -(18) + (5 * 5 + -7) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 5 4 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 8) + -(5 * 5 + 11 * X) + 6 + -(17) + (5 * 5 + -8) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 3 6 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 10) + -(5 * 5 + 11 * X) + 4 + -(15) + (5 * 5 + -10) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 9 0 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 2) + -(-1 * -1 + 11 * X) + 10 + -(-1) + (-1 * -1 + -2) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 5 4 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 6) + -(-1 * -1 + 11 * X) + 6 + -(-5) + (-1 * -1 + -6) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 4 5 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 7) + -(-1 * -1 + 11 * X) + 5 + -(-6) + (-1 * -1 + -7) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 3 6 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 8) + -(-1 * -1 + 11 * X) + 4 + -(-7) + (-1 * -1 + -8) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 1 8 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 10) + -(-1 * -1 + 11 * X) + 2 + -(-9) + (-1 * -1 + -10) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 1 8 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 2) + -(-2 * -2 + 11 * X) + 2 + -(2) + (-2 * -2 + -2) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 8 1 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 6) + -(-2 * -2 + 11 * X) + 9 + -(-2) + (-2 * -2 + -6) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 7 2 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 7) + -(-2 * -2 + 11 * X) + 8 + -(-3) + (-2 * -2 + -7) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 6 3 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 8) + -(-2 * -2 + 11 * X) + 7 + -(-4) + (-2 * -2 + -8) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 4 5 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 10) + -(-2 * -2 + 11 * X) + 5 + -(-6) + (-2 * -2 + -10) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 6 3 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 2) + -(-3 * -3 + 11 * X) + 7 + -(7) + (-3 * -3 + -2) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 2 7 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 6) + -(-3 * -3 + 11 * X) + 3 + -(3) + (-3 * -3 + -6) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 1 8 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 7) + -(-3 * -3 + 11 * X) + 2 + -(2) + (-3 * -3 + -7) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 0 9 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 8) + -(-3 * -3 + 11 * X) + 1 + -(1) + (-3 * -3 + -8) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(-1)) 9 0 (by calc (11 : Int) * (k + -X + -(-1)) = (11 * k + 10) + -(-3 * -3 + 11 * X) + 10 + -(-1) + (-3 * -3 + -10) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 2 7 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 2) + -(-4 * -4 + 11 * X) + 3 + -(14) + (-4 * -4 + -2) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 9 0 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 6) + -(-4 * -4 + 11 * X) + 10 + -(10) + (-4 * -4 + -6) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 8 1 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 7) + -(-4 * -4 + 11 * X) + 9 + -(9) + (-4 * -4 + -7) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 7 2 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 8) + -(-4 * -4 + 11 * X) + 8 + -(8) + (-4 * -4 + -8) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(0)) 5 4 (by calc (11 : Int) * (k + -X + -(0)) = (11 * k + 10) + -(-4 * -4 + 11 * X) + 6 + -(6) + (-4 * -4 + -10) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(2)) 0 9 (by calc (11 : Int) * (k + -X + -(2)) = (11 * k + 2) + -(-5 * -5 + 11 * X) + 1 + -(23) + (-5 * -5 + -2) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 7 2 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 6) + -(-5 * -5 + 11 * X) + 8 + -(19) + (-5 * -5 + -6) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 6 3 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 7) + -(-5 * -5 + 11 * X) + 7 + -(18) + (-5 * -5 + -7) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 5 4 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 8) + -(-5 * -5 + 11 * X) + 6 + -(17) + (-5 * -5 + -8) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 10 (k + -X + -(1)) 3 6 (by calc (11 : Int) * (k + -X + -(1)) = (11 * k + 10) + -(-5 * -5 + 11 * X) + 4 + -(15) + (-5 * -5 + -10) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl

/-- **c_W(n) = 0 for n a non-square mod 11.** -/
theorem cw11_zero (W : Int × Int → Int × Int) (n : Nat) (k : Int) (hn : Int.ofNat n = 11 * k + 2 ∨ Int.ofNat n = 11 * k + 6 ∨ Int.ofNat n = 11 * k + 7 ∨ Int.ofNat n = 11 * k + 8 ∨ Int.ofNat n = 11 * k + 10) : cw11 W n = (Ring11.ring11 LibInt.intR).zero := by
  unfold cw11
  rw [sumK_ext (Ring11.ring11 LibInt.intR) _ (fun _ => (Ring11.ring11 LibInt.intR).zero) (fun z => by
    rw [I11_neg _ _ (fun h => en_mod11 z k (by rw [h.1]; exact hn))]; lib_ring)]
  exact zsum11 _

def Pi : Int × Int := (Int.ofNat (P + 1 + 1), 0)

theorem en_Pi : en (Pi P) = Int.ofNat ((P + 1 + 1) * (P + 1 + 1)) := by
  show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) + Int.ofNat (P + 1 + 1) * 0 + 3 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_Pi : nrm (Pi P) = (P + 1 + 1) * (P + 1 + 1) := Int.ofNat.inj (by rw [nrm_cast, en_Pi])

theorem cj_Pi : cj (Pi P) = Pi P := Prod.ext (by show Int.ofNat (P + 1 + 1) + 0 = Int.ofNat (P + 1 + 1); lib_int) (by show -(0 : Int) = 0; rfl)

theorem not_p (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) (z : Int × Int) (h : nrm z = P + 1 + 1) : False := by
  obtain ⟨K, hK⟩ := hc
  exact en_mod11 z K (by rw [← nrm_cast, h]; exact hK)

theorem dvd_conv (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) : ∀ d, d ∣ (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1 :=
  fun d ⟨c, hc⟩ => hpr d ⟨c, by rw [hc]; lib_nat⟩

/-- the two factor case: a b = p², p ∤ … ⇒ a = 1 or b = 1 (a = p is excluded separately). -/
theorem split_sq (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Nat) (h : a * b = (P + 1 + 1) * (P + 1 + 1)) :
    a = 1 ∨ b = 1 ∨ a = P + 1 + 1 := by
  cases euclid_prime (dvd_conv P hpr) (show (P + 1 + 1) ∣ a * b from ⟨P + 1 + 1, h⟩) with
  | inl ha =>
    obtain ⟨s, hs⟩ := ha
    have e : s * b = P + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (by rw [show (P + 1 + 1) * (s * b) = (P + 1 + 1) * s * b by lib_nat, ← hs, h])
    cases hpr s ⟨b, by rw [← e]; lib_nat⟩ with
    | inl s1 => exact Or.inr (Or.inr (by rw [hs, s1]; lib_nat))
    | inr sp =>
      refine Or.inr (Or.inl ?_)
      rw [sp] at e
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (e.trans (Nat.mul_one _).symm)
  | inr hb =>
    obtain ⟨s, hs⟩ := hb
    have e : a * s = P + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (by
      rw [show (P + 1 + 1) * (a * s) = a * ((P + 1 + 1) * s) by lib_nat, ← hs, h])
    cases hpr a ⟨s, by rw [← e]; lib_nat⟩ with
    | inl a1 => exact Or.inl a1
    | inr ap => exact Or.inr (Or.inr ap)

/-- **p ≡ 2 (mod 3) stays prime in ℤ[ω].** -/
theorem inert_div (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) (x y : Int × Int)
    (h : Dvd' (Pi P) ((Ring11.ring11 LibInt.intR).mul x y)) : Dvd' (Pi P) x ∨ Dvd' (Pi P) y := by
  match egcd_exists _ (Pi P) x (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = (P + 1 + 1) * (P + 1 + 1) := by rw [← nrm_mul, ← hc1, nrm_Pi]
    rcases split_sq P hpr _ _ hdc with h1 | h1 | h1
    · refine Or.inr (eeuclid (Pi P) x y ((Ring11.ring11 LibInt.intR).mul (cj d) X) ((Ring11.ring11 LibInt.intR).mul (cj d) Y) ?_ h)
      rw [show (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (cj d) X) (Pi P)) ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (cj d) Y) x)
          = (Ring11.ring11 LibInt.intR).mul (cj d) ((Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul X (Pi P)) ((Ring11.ring11 LibInt.intR).mul Y x)) by lib_ring,
        ← hd, (Ring11.ring11 LibInt.intR).mul_comm, unit_inv d h1]
    · refine Or.inl ⟨(Ring11.ring11 LibInt.intR).mul (cj c1) c2, ?_⟩
      have hd' : d = (Ring11.ring11 LibInt.intR).mul (Pi P) (cj c1) := by
        rw [hc1]
        calc d = (Ring11.ring11 LibInt.intR).mul d (Ring11.ring11 LibInt.intR).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 h1]; lib_ring
      rw [hc2, hd']; lib_ring
    · exact (not_p P hc d h1).elim

theorem nat_pow2 (k : Nat) : (P + 1 + 1) ^ (2 * (k + 1)) = (P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
  show (P + 1 + 1) ^ (2 * k) * (P + 1 + 1) * (P + 1 + 1) = _
  lib_nat

/-- **Factorisation above an inert prime.** -/
theorem factor_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ (2 * k) → ∃ u, nrm u = 1 ∧ α = (Ring11.ring11 LibInt.intR).mul u (pw (Ring11.ring11 LibInt.intR) (Pi P) k)
  | 0, α, h => ⟨α, h, by show α = (Ring11.ring11 LibInt.intR).mul α (Ring11.ring11 LibInt.intR).one; lib_ring⟩
  | k + 1, α, h => by
    have hdiv : Dvd' (Pi P) ((Ring11.ring11 LibInt.intR).mul α (cj α)) := by
      refine ⟨(Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h, nat_pow2]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0)
        show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k)) = _
        show _ = Int.ofNat (P + 1 + 1) * (Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k))) + -(0 * 0)
        lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Ring11.ring11 LibInt.intR).mul (Pi P) β) = (P + 1 + 1) ^ (2 * (k + 1)) → nrm β = (P + 1 + 1) ^ (2 * k) := fun β hb => by
      rw [nrm_mul, nrm_Pi, nat_pow2] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hb
    have hβ : ∃ β, α = (Ring11.ring11 LibInt.intR).mul (Pi P) β := by
      cases inert_div P hpr hc α (cj α) hdiv with
      | inl hα => exact hα
      | inr hα =>
        obtain ⟨β, hβ⟩ := hα
        exact ⟨cj β, by rw [← cj_Pi P, ← cj_mul, ← hβ, cj_cj]⟩
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨u, hu, he⟩ := factor_inert hpr hc k β (cancel β (by rw [← hβ]; exact h))
    refine ⟨u, hu, ?_⟩
    rw [hβ, he]; show _ = (Ring11.ring11 LibInt.intR).mul u ((Ring11.ring11 LibInt.intR).mul (pw (Ring11.ring11 LibInt.intR) (Pi P) k) (Pi P)); lib_ring

def nPi : Int × Int := (-Int.ofNat (P + 1 + 1), 0)

theorem prim_nPi (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) : Prim11 (nPi P) := by
  obtain ⟨K, hK | hK | hK | hK | hK⟩ := hc
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inr (by show -Int.ofNat (P + 1 + 1) + 6 * 0 = _; rw [hK]; lib_int)))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 6 * 0 = _; rw [hK]; lib_int)))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 6 * 0 = _; rw [hK]; lib_int))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 6 * 0 = _; rw [hK]; lib_int)))⟩
  · exact ⟨-K + -1, (Or.inl (by show -Int.ofNat (P + 1 + 1) + 6 * 0 = _; rw [hK]; lib_int))⟩

theorem pw_neg (k : Nat) : pw (Ring11.ring11 LibInt.intR) (Pi P) k =
    (Ring11.ring11 LibInt.intR).mul (pw (Ring11.ring11 LibInt.intR) ((Ring11.ring11 LibInt.intR).neg (Ring11.ring11 LibInt.intR).one) k) (pw (Ring11.ring11 LibInt.intR) (nPi P) k) := by
  rw [← Frobenius.pw_mul]
  congr 1
  apply Prod.ext
  · show Int.ofNat (P + 1 + 1) = -1 * -Int.ofNat (P + 1 + 1) + -(-0 * 0 + -0 * 0 + -0 * 0); lib_int
  · show (0 : Int) = -1 * 0 + -0 * -Int.ofNat (P + 1 + 1) + -0 * 0; lib_int

theorem nrm_neg_one_pw : ∀ k, nrm (pw (Ring11.ring11 LibInt.intR) ((Ring11.ring11 LibInt.intR).neg (Ring11.ring11 LibInt.intR).one) k) = 1
  | 0 => rfl
  | k + 1 => by
    show nrm ((Ring11.ring11 LibInt.intR).mul _ _) = 1
    rw [nrm_mul, nrm_neg_one_pw k]; rfl

/-- **The primary elements of norm p^(2k) are (−p)^k.** -/
theorem prim_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) (k : Nat) (α : Int × Int)
    (hα : nrm α = (P + 1 + 1) ^ (2 * k)) (pα : Prim11 α) : α = pw (Ring11.ring11 LibInt.intR) (nPi P) k := by
  obtain ⟨u, hu, he⟩ := factor_inert P hpr hc k α hα
  rw [pw_neg] at he
  generalize hv : (Ring11.ring11 LibInt.intR).mul u (pw (Ring11.ring11 LibInt.intR) ((Ring11.ring11 LibInt.intR).neg (Ring11.ring11 LibInt.intR).one) k) = v
  have he' : α = (Ring11.ring11 LibInt.intR).mul v (pw (Ring11.ring11 LibInt.intR) (nPi P) k) := by
    rw [he, ← hv]; lib_ring
  have hv1 : nrm v = 1 := by rw [← hv, nrm_mul, hu, nrm_neg_one_pw]
  have v1 := unit_one11 v _ (nrm_one_eq v hv1) (prim11_pow _ (prim_nPi P hc) k) (by rw [← he']; exact pα)
  rw [he', v1]; lib_ring

theorem nrm_nPi : nrm (nPi P) = (P + 1 + 1) * (P + 1 + 1) := by
  apply Int.ofNat.inj; rw [nrm_cast]
  show -Int.ofNat (P + 1 + 1) * -Int.ofNat (P + 1 + 1) + -Int.ofNat (P + 1 + 1) * 0 + 3 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_nPi_pw (k : Nat) : nrm (pw (Ring11.ring11 LibInt.intR) (nPi P) k) = (P + 1 + 1) ^ (2 * k) := by
  rw [HeckePrime11.nrm_pw, nrm_nPi]
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((P + 1 + 1) * (P + 1 + 1)) ^ k * ((P + 1 + 1) * (P + 1 + 1)) = _
    rw [ih, nat_pow2]; lib_nat

/-- **c_W(p^(2k)) = W((−p)^k)** at an inert prime. -/
theorem cw11_even (W : Int × Int → Int × Int) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) (k : Nat) :
    cw11 W ((P + 1 + 1) ^ (2 * k)) = W (pw (Ring11.ring11 LibInt.intR) (nPi P) k) := by
  have hPD : PD11 ((P + 1 + 1) ^ (2 * k)) (pw (Ring11.ring11 LibInt.intR) (nPi P) k) :=
    ⟨by rw [← nrm_cast, nrm_nPi_pw], prim11_pow _ (prim_nPi P hc) k⟩
  unfold cw11
  rw [sumK_ext (Ring11.ring11 LibInt.intR) _ (fun z => (Ring11.ring11 LibInt.intR).mul (delta (Ring11.ring11 LibInt.intR) z (pw (Ring11.ring11 LibInt.intR) (nPi P) k)) (W z)) (fun z => by
    by_cases hz : PD11 ((P + 1 + 1) ^ (2 * k)) z
    · have e := prim_inert P hpr hc k z (Int.ofNat.inj (by rw [nrm_cast, hz.1])) hz.2
      rw [I11_pos _ _ hz]; unfold delta; rw [ite_pos' _ _ e]
    · rw [I11_neg _ _ hz]; unfold delta
      rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact hPD))])]
  have hb := abs_le11 _ _ hPD.1
  exact HeckeMult.pick_box (Ring11.ring11 LibInt.intR) W _ _ hb.1 hb.2

theorem sq11 (Y L : Int) (hL : Y = 11 * L + 2 ∨ Y = 11 * L + 6 ∨ Y = 11 * L + 7 ∨ Y = 11 * L + 8 ∨ Y = 11 * L + 10) : ∃ M : Int, Y * Y = 11 * M + 1 ∨ Y * Y = 11 * M + 3 ∨ Y * Y = 11 * M + 4 ∨ Y * Y = 11 * M + 5 ∨ Y * Y = 11 * M + 9 := by
  rcases hL with hL | hL | hL | hL | hL
  · exact ⟨(4) * L + (11) * L * L, (Or.inr (Or.inr (Or.inl (by rw [hL]; lib_int))))⟩
  · exact ⟨(3) + (12) * L + (11) * L * L, (Or.inr (Or.inl (by rw [hL]; lib_int)))⟩
  · exact ⟨(4) + (14) * L + (11) * L * L, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hL]; lib_int)))))⟩
  · exact ⟨(5) + (16) * L + (11) * L * L, (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hL]; lib_int)))))⟩
  · exact ⟨(9) + (20) * L + (11) * L * L, (Or.inl (by rw [hL]; lib_int))⟩

theorem step11_0 (X K M Z : Int) (hK : X = 11 * K + 2) (hM : Z = 11 * M + 1 ∨ Z = 11 * M + 3 ∨ Z = 11 * M + 4 ∨ Z = 11 * M + 5 ∨ Z = 11 * M + 9) :
    ∃ W : Int, X * Z = 11 * W + 2 ∨ X * Z = 11 * W + 6 ∨ X * Z = 11 * W + 7 ∨ X * Z = 11 * W + 8 ∨ X * Z = 11 * W + 10 := by
  rcases hM with hM | hM | hM | hM | hM <;> rw [hK, hM]
  · exact ⟨K + (11) * K * M + (2) * M, (Or.inl (by lib_int))⟩
  · exact ⟨(3) * K + (11) * K * M + (2) * M, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(4) * K + (11) * K * M + (2) * M, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(5) * K + (11) * K * M + (2) * M, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(1) + (9) * K + (11) * K * M + (2) * M, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩

theorem step11_1 (X K M Z : Int) (hK : X = 11 * K + 6) (hM : Z = 11 * M + 1 ∨ Z = 11 * M + 3 ∨ Z = 11 * M + 4 ∨ Z = 11 * M + 5 ∨ Z = 11 * M + 9) :
    ∃ W : Int, X * Z = 11 * W + 2 ∨ X * Z = 11 * W + 6 ∨ X * Z = 11 * W + 7 ∨ X * Z = 11 * W + 8 ∨ X * Z = 11 * W + 10 := by
  rcases hM with hM | hM | hM | hM | hM <;> rw [hK, hM]
  · exact ⟨K + (11) * K * M + (6) * M, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(1) + (3) * K + (11) * K * M + (6) * M, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(2) + (4) * K + (11) * K * M + (6) * M, (Or.inl (by lib_int))⟩
  · exact ⟨(2) + (5) * K + (11) * K * M + (6) * M, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(4) + (9) * K + (11) * K * M + (6) * M, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩

theorem step11_2 (X K M Z : Int) (hK : X = 11 * K + 7) (hM : Z = 11 * M + 1 ∨ Z = 11 * M + 3 ∨ Z = 11 * M + 4 ∨ Z = 11 * M + 5 ∨ Z = 11 * M + 9) :
    ∃ W : Int, X * Z = 11 * W + 2 ∨ X * Z = 11 * W + 6 ∨ X * Z = 11 * W + 7 ∨ X * Z = 11 * W + 8 ∨ X * Z = 11 * W + 10 := by
  rcases hM with hM | hM | hM | hM | hM <;> rw [hK, hM]
  · exact ⟨K + (11) * K * M + (7) * M, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(1) + (3) * K + (11) * K * M + (7) * M, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(2) + (4) * K + (11) * K * M + (7) * M, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(3) + (5) * K + (11) * K * M + (7) * M, (Or.inl (by lib_int))⟩
  · exact ⟨(5) + (9) * K + (11) * K * M + (7) * M, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩

theorem step11_3 (X K M Z : Int) (hK : X = 11 * K + 8) (hM : Z = 11 * M + 1 ∨ Z = 11 * M + 3 ∨ Z = 11 * M + 4 ∨ Z = 11 * M + 5 ∨ Z = 11 * M + 9) :
    ∃ W : Int, X * Z = 11 * W + 2 ∨ X * Z = 11 * W + 6 ∨ X * Z = 11 * W + 7 ∨ X * Z = 11 * W + 8 ∨ X * Z = 11 * W + 10 := by
  rcases hM with hM | hM | hM | hM | hM <;> rw [hK, hM]
  · exact ⟨K + (11) * K * M + (8) * M, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(2) + (3) * K + (11) * K * M + (8) * M, (Or.inl (by lib_int))⟩
  · exact ⟨(2) + (4) * K + (11) * K * M + (8) * M, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(3) + (5) * K + (11) * K * M + (8) * M, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(6) + (9) * K + (11) * K * M + (8) * M, (Or.inr (Or.inl (by lib_int)))⟩

theorem step11_4 (X K M Z : Int) (hK : X = 11 * K + 10) (hM : Z = 11 * M + 1 ∨ Z = 11 * M + 3 ∨ Z = 11 * M + 4 ∨ Z = 11 * M + 5 ∨ Z = 11 * M + 9) :
    ∃ W : Int, X * Z = 11 * W + 2 ∨ X * Z = 11 * W + 6 ∨ X * Z = 11 * W + 7 ∨ X * Z = 11 * W + 8 ∨ X * Z = 11 * W + 10 := by
  rcases hM with hM | hM | hM | hM | hM <;> rw [hK, hM]
  · exact ⟨K + (11) * K * M + (10) * M, (Or.inr (Or.inr (Or.inr (Or.inr (by lib_int)))))⟩
  · exact ⟨(2) + (3) * K + (11) * K * M + (10) * M, (Or.inr (Or.inr (Or.inr (Or.inl (by lib_int)))))⟩
  · exact ⟨(3) + (4) * K + (11) * K * M + (10) * M, (Or.inr (Or.inr (Or.inl (by lib_int))))⟩
  · exact ⟨(4) + (5) * K + (11) * K * M + (10) * M, (Or.inr (Or.inl (by lib_int)))⟩
  · exact ⟨(8) + (9) * K + (11) * K * M + (10) * M, (Or.inl (by lib_int))⟩

theorem step11 (X Y K L : Int) (hK : X = 11 * K + 2 ∨ X = 11 * K + 6 ∨ X = 11 * K + 7 ∨ X = 11 * K + 8 ∨ X = 11 * K + 10) (hL : Y = 11 * L + 2 ∨ Y = 11 * L + 6 ∨ Y = 11 * L + 7 ∨ Y = 11 * L + 8 ∨ Y = 11 * L + 10) :
    ∃ W : Int, X * Y * Y = 11 * W + 2 ∨ X * Y * Y = 11 * W + 6 ∨ X * Y * Y = 11 * W + 7 ∨ X * Y * Y = 11 * W + 8 ∨ X * Y * Y = 11 * W + 10 := by
  obtain ⟨M, hM⟩ := sq11 Y L hL
  have e : X * Y * Y = X * (Y * Y) := by lib_int
  rw [e]
  rcases hK with hK | hK | hK | hK | hK
  · exact step11_0 _ K M _ hK hM
  · exact step11_1 _ K M _ hK hM
  · exact step11_2 _ K M _ hK hM
  · exact step11_3 _ K M _ hK hM
  · exact step11_4 _ K M _ hK hM

theorem pow_odd (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) (k : Nat) : ∃ K : Int, Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 11 * K + 2 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 11 * K + 6 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 11 * K + 7 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 11 * K + 8 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 11 * K + 10 := by
  obtain ⟨L, hL⟩ := hc
  induction k with
  | zero => exact ⟨L, by rw [show (P + 1 + 1) ^ (2 * 0 + 1) = P + 1 + 1 from Nat.one_mul _]; exact hL⟩
  | succ k ih =>
    obtain ⟨K, hK⟩ := ih
    have e : Int.ofNat ((P + 1 + 1) ^ (2 * (k + 1) + 1)) = Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) * Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]; rfl
    rw [e]
    exact step11 _ _ K L hK hL

/-- **c_W(p^(2k+1)) = 0** at an inert prime. -/
theorem cw11_odd (W : Int × Int → Int × Int) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) (k : Nat) : cw11 W ((P + 1 + 1) ^ (2 * k + 1)) = (Ring11.ring11 LibInt.intR).zero := by
  obtain ⟨K, hK⟩ := pow_odd P hc k
  exact cw11_zero W _ K hK

end Inert11

#print axioms Inert11.en_mod11
#print axioms Inert11.cw11_zero
#print axioms Inert11.en_Pi
#print axioms Inert11.nrm_Pi
#print axioms Inert11.cj_Pi
#print axioms Inert11.not_p
#print axioms Inert11.dvd_conv
#print axioms Inert11.split_sq
#print axioms Inert11.inert_div
#print axioms Inert11.nat_pow2
#print axioms Inert11.factor_inert
#print axioms Inert11.prim_nPi
#print axioms Inert11.pw_neg
#print axioms Inert11.nrm_neg_one_pw
#print axioms Inert11.prim_inert
#print axioms Inert11.nrm_nPi
#print axioms Inert11.nrm_nPi_pw
#print axioms Inert11.cw11_even
#print axioms Inert11.sq11
#print axioms Inert11.step11_0
#print axioms Inert11.step11_1
#print axioms Inert11.step11_2
#print axioms Inert11.step11_3
#print axioms Inert11.step11_4
#print axioms Inert11.step11
#print axioms Inert11.pow_odd
#print axioms Inert11.cw11_odd
