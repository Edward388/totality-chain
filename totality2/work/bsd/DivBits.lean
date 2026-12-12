/-
  bsd/DivBits.lean — T39 (goal G289e-6c): a divisor of p²·M is p^bit·(divisor of M)·m², by bsd/DivSplit twice.
    fbN p b           p if b, else 1 (naturals)
    split_p1          g ∣ p·M   ⇒  g = fbN p bit · g′,          g′ ∣ M
    split_p2          g ∣ p²·M  ⇒  g = fbN p bit · g′ · m²,     g′ ∣ M
    prime2, prime3    the divisors of 2, 3 are 1 and themselves (finite table, rfl)
  Lean 4 core plus bsd/DivSplit, bsd/SqRes (dvd_tab, or_cases), lib/Gcd.
-/
import bsd.DivSplit
import bsd.SqRes

namespace DivBits
open LibGcd LibInt SqRes Res97b

def fbN (p : Nat) : Bool → Nat
  | true => p
  | false => 1

theorem split_p1 {p g M : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : 0 < p) (h : g ∣ p * M) :
    ∃ bit : Bool, ∃ g' : Nat, g = fbN p bit * g' ∧ g' ∣ M := by
  cases DivSplit.dvd_prime_mul hp hp0 h with
  | inl h1 => exact ⟨false, g, by show g = 1 * g; lib_nat, h1⟩
  | inr h1 =>
    obtain ⟨g1, e1, h2⟩ := h1
    exact ⟨true, g1, by rw [e1]; rfl, h2⟩

theorem split_p2 {p g M : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : 0 < p) (h : g ∣ p * (p * M)) :
    ∃ bit : Bool, ∃ g' m : Nat, g = fbN p bit * g' * (m * m) ∧ g' ∣ M := by
  cases DivSplit.dvd_prime_mul hp hp0 h with
  | inl h1 =>
    cases DivSplit.dvd_prime_mul hp hp0 h1 with
    | inl h2 => exact ⟨false, g, 1, by show g = 1 * g * (1 * 1); lib_nat, h2⟩
    | inr h2 =>
      obtain ⟨g1, e1, h3⟩ := h2
      exact ⟨true, g1, 1, by rw [e1]; show p * g1 = p * g1 * (1 * 1); lib_nat, h3⟩
  | inr h1 =>
    obtain ⟨g1, e1, h2⟩ := h1
    cases DivSplit.dvd_prime_mul hp hp0 h2 with
    | inl h3 => exact ⟨true, g1, 1, by rw [e1]; show p * g1 = p * g1 * (1 * 1); lib_nat, h3⟩
    | inr h3 =>
      obtain ⟨g2, e2, h4⟩ := h3
      exact ⟨false, g2, p, by rw [e1, e2]; show p * (p * g2) = 1 * g2 * (p * p); lib_nat, h4⟩

theorem prime2_ok : allBelow (fun k => imp (Nat.beq (2 % k) 0) (Nat.beq k 1 || Nat.beq k 2)) (2 + 1) = true := rfl
theorem prime3_ok : allBelow (fun k => imp (Nat.beq (3 % k) 0) (Nat.beq k 1 || Nat.beq k 3)) (3 + 1) = true := rfl

theorem prime2 : ∀ d, d ∣ 2 → d = 1 ∨ d = 2 := fun d hd => by
  have h : (Nat.beq d 1 || Nat.beq d 2) = true :=
    dvd_tab 2 (Nat.succ_pos 1) (fun k => Nat.beq k 1 || Nat.beq k 2) prime2_ok d hd
  cases or_cases h with
  | inl h1 => exact Or.inl (LibMod.beq_true h1)
  | inr h2 => exact Or.inr (LibMod.beq_true h2)

theorem prime3 : ∀ d, d ∣ 3 → d = 1 ∨ d = 3 := fun d hd => by
  have h : (Nat.beq d 1 || Nat.beq d 3) = true :=
    dvd_tab 3 (Nat.succ_pos 2) (fun k => Nat.beq k 1 || Nat.beq k 3) prime3_ok d hd
  cases or_cases h with
  | inl h1 => exact Or.inl (LibMod.beq_true h1)
  | inr h2 => exact Or.inr (LibMod.beq_true h2)

end DivBits

#print axioms DivBits.split_p1
#print axioms DivBits.split_p2
#print axioms DivBits.prime2_ok
#print axioms DivBits.prime3_ok
#print axioms DivBits.prime2
#print axioms DivBits.prime3
