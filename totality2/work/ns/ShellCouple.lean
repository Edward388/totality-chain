/-
  ns/ShellCouple — G859c2-s6g-rg: the exact dyadic locality of a triad, in magnitudes.
  A triad k = p + q obeys |k| ≤ |p| + |q|; with |p| < 2^a, |q| < 2^b (a ≤ b) this forces |k| < 2^(b+1), and an output
  in the shell |k| ≥ 2^(c+1) needs the larger source below 2^b with c + 1 ≤ b. These are the structural half of the
  shell-coupling locality measured in a2_shell (NS_MAP, RG route).

    pow2_le      a ≤ b ⇒ 2^a ≤ 2^b
    pow2_succ    2^(b+1) = 2^b + 2^b
    sum_lt       p < 2^a, q < 2^b, a ≤ b ⇒ p + q < 2^(b+1)
    out_lt       k ≤ p + q (same hypotheses) ⇒ k < 2^(b+1)
    src_high     k ≤ p + q, 2^(c+1) ≤ k, p < 2^a, q < 2^b, a ≤ b ⇒ c + 1 ≤ b
    src_big      k ≤ p + q, 2^(c+1) ≤ k, p < 2^c ⇒ 2^c < q

  Lean 4 core only, proofs by hand, no axioms.
-/
import ns.DyadicModelTail
import hodge.NegKernel

namespace ShellCouple

theorem pow2_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  match NegKernel.le_ex h with
  | ⟨d, e⟩ => by rw [e]; exact DyadicModelTail.pow_mono a d

theorem pow2_succ (b : Nat) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b :=
  show 2 ^ b * 2 = 2 ^ b + 2 ^ b from (Nat.mul_succ (2 ^ b) 1).trans (congrArg (· + 2 ^ b) (Nat.mul_one (2 ^ b)))

theorem sum_lt {p q a b : Nat} (hp : p < 2 ^ a) (hq : q < 2 ^ b) (hab : a ≤ b) : p + q < 2 ^ (b + 1) := by
  rw [pow2_succ b]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add hp hq) (Nat.add_le_add_right (pow2_le hab) (2 ^ b))

theorem out_lt {k p q a b : Nat} (hk : k ≤ p + q) (hp : p < 2 ^ a) (hq : q < 2 ^ b) (hab : a ≤ b) : k < 2 ^ (b + 1) :=
  Nat.lt_of_le_of_lt hk (sum_lt hp hq hab)

/-- **Locality from above.** An output in the shell |k| ≥ 2^(c+1) needs the larger source to reach that shell. -/
theorem src_high {k p q a b c : Nat} (hk : k ≤ p + q) (hc : 2 ^ (c + 1) ≤ k) (hp : p < 2 ^ a) (hq : q < 2 ^ b)
    (hab : a ≤ b) : c + 1 ≤ b :=
  match Nat.lt_or_ge b (c + 1) with
  | Or.inl hlt =>
    absurd (Nat.lt_of_le_of_lt hc (out_lt hk hp hq hab))
      (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (pow2_le (Nat.succ_le_succ (Nat.le_of_lt_succ hlt)))))
  | Or.inr hge => hge

/-- **A small source forces a big partner.** -/
theorem src_big {k p q c : Nat} (hk : k ≤ p + q) (hc : 2 ^ (c + 1) ≤ k) (hp : p < 2 ^ c) : 2 ^ c < q := by
  have h1 : 2 ^ c + 2 ^ c ≤ p + q := Nat.le_trans (Nat.le_of_eq (pow2_succ c).symm) (Nat.le_trans hc hk)
  have h2 : p + q < 2 ^ c + q := Nat.add_lt_add_right hp q
  exact Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt h1 h2)

end ShellCouple

#print axioms ShellCouple.pow2_le
#print axioms ShellCouple.pow2_succ
#print axioms ShellCouple.sum_lt
#print axioms ShellCouple.out_lt
#print axioms ShellCouple.src_high
#print axioms ShellCouple.src_big
