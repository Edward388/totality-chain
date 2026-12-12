/-
  lib/AOddPerfect3Class.lean — T46 shared library (shape of an odd perfect number with three prime factors):
    peel          m ≤ n  ⇒  n = m ∨ m + 1 ≤ n
    comp          n = d * k, d ≠ 1, d ≠ n  ⇒  n is not prime
    three_class   p < q < r odd primes, σ(p^a q^b r^c) = 2 p^a q^b r^c  ⇒  p = 3, q = 5, r ∈ {7, 11, 13}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect4

namespace LibAOddPerfect3Class
open DetChain LibInt LibAOddPerfect3 LibAOddPerfect4

theorem peel {n m : Nat} (h : m ≤ n) : n = m ∨ m + 1 ≤ n := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  cases k with
  | zero => exact Or.inl hk.symm
  | succ k => exact Or.inr (Nat.le.intro (k := k) (by rw [← hk, Nat.add_assoc, Nat.add_comm 1 k]))

theorem comp {n : Nat} (d k : Nat) (h : n = d * k) (h1 : d ≠ 1) (h2 : d ≠ n) : ¬ LibPrimePow.Prime n := fun hp =>
  (hp.2 d ⟨k, h⟩).elim h1 h2

theorem split {n m : Nat} (h : m ≤ n) : ∃ k, n = k + m := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  exact ⟨k, by rw [← hk, Nat.add_comm]⟩

/-- **An odd perfect number with three prime factors is 3^a 5^b r^c with r ∈ {7, 11, 13}.** -/
theorem three_class {p q r : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hr : LibPrimePow.Prime r)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r) (a b c : Nat)
    (h : LibDivFun.sig intR 1 (p ^ a * (q ^ b * r ^ c)) = 2 * ((p ^ a * (q ^ b * r ^ c) : Nat) : Int)) :
    p = 3 ∧ q = 5 ∧ (r = 7 ∨ r = 11 ∨ r = 13) := by
  have hqp : q ≠ p := Nat.ne_of_gt hpq
  have hrq : r ≠ q := Nat.ne_of_gt hqr
  have hrp : r ≠ p := Nat.ne_of_gt (Nat.lt_trans hpq hqr)
  have h3p : 3 ≤ p := by obtain ⟨P, hP⟩ := ge3 hp hp2; rw [hP]; exact Nat.le_add_left 3 P
  cases peel h3p with
  | inr h4p =>
    -- p ≥ 5 (p = 4 is not prime)
    have h5p : 5 ≤ p := by
      cases peel h4p with
      | inl e => exact absurd hp (comp 2 2 e (by decide) (by rw [e]; decide))
      | inr h => exact h
    obtain ⟨P, hP⟩ := split h5p
    obtain ⟨Q, hQ⟩ := split (Nat.le_trans h5p (Nat.le_of_lt hpq))
    obtain ⟨R, hR⟩ := split (Nat.le_trans h5p (Nat.le_of_lt (Nat.lt_trans hpq hqr)))
    subst hP; subst hQ; subst hR
    exact absurd h (three_primes_not_perfect hp hq hr (fun e => hqp e.symm) (fun e => hrp e.symm)
      (fun e => hrq e.symm) a b c)
  | inl e3 =>
    subst e3
    refine ⟨rfl, ?_⟩
    -- q ≥ 4; q = 4 is not prime
    have h5q : 5 ≤ q := by
      cases peel (show 4 ≤ q from hpq) with
      | inl e => exact absurd hq (comp 2 2 e (by decide) (by rw [e]; decide))
      | inr h => exact h
    cases peel h5q with
    | inr h6q =>
      -- q ≥ 7, r ≥ 11
      have h7q : 7 ≤ q := by
        cases peel h6q with
        | inl e => exact absurd hq (comp 2 3 e (by decide) (by rw [e]; decide))
        | inr h => exact h
      have h8r : 8 ≤ r := Nat.le_trans (Nat.succ_le_succ h7q) hqr
      have h11r : 11 ≤ r := by
        cases peel h8r with
        | inl e => exact absurd hr (comp 2 4 e (by decide) (by rw [e]; decide))
        | inr h9 =>
          cases peel h9 with
          | inl e => exact absurd hr (comp 3 3 e (by decide) (by rw [e]; decide))
          | inr h10 =>
            cases peel h10 with
            | inl e => exact absurd hr (comp 2 5 e (by decide) (by rw [e]; decide))
            | inr h => exact h
      obtain ⟨Q, hQ⟩ := split h7q
      obtain ⟨R, hR⟩ := split h11r
      subst hQ; subst hR
      exact absurd h (three_7_11_not_perfect hq hr (fun e => hrq e.symm) a b c)
    | inl e5 =>
      subst e5
      refine ⟨rfl, ?_⟩
      have h6r : 6 ≤ r := hqr
      cases peel h6r with
      | inl e => exact absurd hr (comp 2 3 e (by decide) (by rw [e]; decide))
      | inr h7 =>
      cases peel h7 with
      | inl e => exact Or.inl e
      | inr h8 =>
      cases peel h8 with
      | inl e => exact absurd hr (comp 2 4 e (by decide) (by rw [e]; decide))
      | inr h9 =>
      cases peel h9 with
      | inl e => exact absurd hr (comp 3 3 e (by decide) (by rw [e]; decide))
      | inr h10 =>
      cases peel h10 with
      | inl e => exact absurd hr (comp 2 5 e (by decide) (by rw [e]; decide))
      | inr h11 =>
      cases peel h11 with
      | inl e => exact Or.inr (Or.inl e)
      | inr h12 =>
      cases peel h12 with
      | inl e => exact absurd hr (comp 2 6 e (by decide) (by rw [e]; decide))
      | inr h13 =>
      cases peel h13 with
      | inl e => exact Or.inr (Or.inr e)
      | inr h14 =>
      cases peel h14 with
      | inl e => exact absurd hr (comp 2 7 e (by decide) (by rw [e]; decide))
      | inr h15 =>
      cases peel h15 with
      | inl e => exact absurd hr (comp 3 5 e (by decide) (by rw [e]; decide))
      | inr h16 =>
      cases peel h16 with
      | inl e => exact absurd hr (comp 2 8 e (by decide) (by rw [e]; decide))
      | inr h17 =>
      obtain ⟨R, hR⟩ := split h17
      subst hR
      exact absurd h (three_5_17_not_perfect hr a b c)

end LibAOddPerfect3Class

#print axioms LibAOddPerfect3Class.peel
#print axioms LibAOddPerfect3Class.comp
#print axioms LibAOddPerfect3Class.split
#print axioms LibAOddPerfect3Class.three_class
