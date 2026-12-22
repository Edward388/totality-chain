/-
  lib/acc/AccSymCoprime.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 95: an output function
  with two periods p and q with a·p = b·q + 1 is constant, so a SYM∘AND whose output function is periodic for two
  coprime moduli computes a constant: the conversion of a mixed-modulus ACC0 circuit must use one common modulus
  m = lcm (the period of the output function), and the switch bound of AccSymSwitch holds with that m.
    per_mul, step_one, const_of_coprime
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibAccSymCoprime

theorem per_mul (h : Nat → Bool) (p : Nat) (hp : ∀ i, h (i + p) = h i) (i : Nat) : ∀ j, h (i + p * j) = h i
  | 0 => rfl
  | j + 1 => by
    have e : i + p * (j + 1) = i + p * j + p := (Nat.add_assoc i (p * j) p).symm
    rw [e, hp]
    exact per_mul h p hp i j

theorem step_one (h : Nat → Bool) (p q a b : Nat) (hp : ∀ i, h (i + p) = h i) (hq : ∀ i, h (i + q) = h i)
    (hab : p * a = q * b + 1) (i : Nat) : h (i + 1) = h i := by
  have h1 : h (i + 1 + q * b) = h (i + 1) := per_mul h q hq (i + 1) b
  have e : i + 1 + q * b = i + p * a := by rw [hab]; generalize q * b = y; lib_nat
  rw [e, per_mul h p hp i a] at h1
  exact h1.symm

/-- **Two coprime periods: the output function is constant.** -/
theorem const_of_coprime (h : Nat → Bool) (p q a b : Nat) (hp : ∀ i, h (i + p) = h i) (hq : ∀ i, h (i + q) = h i)
    (hab : p * a = q * b + 1) : ∀ i, h i = h 0
  | 0 => rfl
  | i + 1 => (step_one h p q a b hp hq hab i).trans (const_of_coprime h p q a b hp hq hab i)

end LibAccSymCoprime

#print axioms LibAccSymCoprime.per_mul
#print axioms LibAccSymCoprime.step_one
#print axioms LibAccSymCoprime.const_of_coprime
