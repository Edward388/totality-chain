/-
  lib/acc/AccMagLinBreak.lean — T46 shared library, P vs NP cells 4 and 5' (work/PNP_MAG.md, last link): where the
  easy-witness route to NP ⊄ ACC0 breaks. Murray–Williams (STOC 2018, Lemma 1.2) give easy witnesses for NP from
  NP ⊂ SIZE[n^k] (witness circuits of size n^(c·k^3)), so ew_np holds for general circuits; their Theorem 1.1 then
  needs GAP-C-UNSAT on n-input circuits of size 2^(ε·n) in time 2^((1−ε)·n) (the linear regime, A3-EW / LinSat).
  The ACC0 → SYM∘AND transformation turns size s into a table with exponent (log s)^D (D ≥ 2), and with
  log s = (p/q)·n this exponent exceeds n for every large n:
    lin_break   1 ≤ p, 1 ≤ D', q^(D'+1) < n  ⇒  q^(D'+1)·n < (p·n)^(D'+1), i.e. ((p/q)·n)^(D'+1) > n
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccMagLinBreak

/-- **The SYM∘AND table exponent overtakes n in the linear regime.** -/
theorem pow_mono_l {a b : Nat} (h : a ≤ b) : ∀ K, a ^ K ≤ b ^ K
  | 0 => Nat.le_refl 1
  | K + 1 => Nat.mul_le_mul (pow_mono_l h K) h

theorem self_le_pow (n : Nat) (n0 : 0 < n) : ∀ D, 1 ≤ D → n ≤ n ^ D
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => Nat.le_of_eq (Nat.one_mul n).symm
  | D + 2, _ => Nat.le_trans (self_le_pow n n0 (D + 1) (Nat.succ_le_succ (Nat.zero_le D)))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ n0))

/-- **The SYM∘AND table exponent overtakes n in the linear regime.** -/
theorem lin_break (p q n D' : Nat) (hp : 1 ≤ p) (hD : 1 ≤ D') (hn : q ^ (D' + 1) < n) :
    q ^ (D' + 1) * n < (p * n) ^ (D' + 1) := by
  have n0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  have h0 : q ^ (D' + 1) * n < (q ^ (D' + 1) + 1) * n :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right n0) (Nat.le_of_eq (Nat.succ_mul _ n).symm)
  have h1 : (q ^ (D' + 1) + 1) * n ≤ n * n := Nat.mul_le_mul_right n hn
  have h3 : n * n ≤ n ^ (D' + 1) := Nat.mul_le_mul_right n (self_le_pow n n0 D' hD)
  have h4 : n ^ (D' + 1) ≤ (p * n) ^ (D' + 1) :=
    pow_mono_l (Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm) (Nat.mul_le_mul_right n hp)) _
  exact Nat.lt_of_lt_of_le h0 (Nat.le_trans h1 (Nat.le_trans h3 h4))

end LibAccMagLinBreak

#print axioms LibAccMagLinBreak.pow_mono_l
#print axioms LibAccMagLinBreak.self_le_pow
#print axioms LibAccMagLinBreak.lin_break
