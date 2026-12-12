/-
  ns/ShellIndex — G859c2-s6g-sum: every positive magnitude lies in exactly one dyadic shell 2^j ≤ k < 2^(j+1).

    shell_exists   0 < k ⇒ ∃ j, 2^j ≤ k ∧ k < 2^(j+1)
    shell_unique   2^i ≤ k < 2^(i+1) and 2^j ≤ k < 2^(j+1) ⇒ i = j
    shell_out_le   k ≤ p + q, p < 2^(a+1), q < 2^(b+1), a ≤ b, 2^j ≤ k ⇒ j ≤ b + 1

  Lean 4 core only, proofs by hand, no axioms.
-/
import ns.ShellCouple

namespace ShellIndex
open ShellCouple

/-- **Existence of the shell.** -/
theorem shell_exists : ∀ k, 0 < k → ∃ j, 2 ^ j ≤ k ∧ k < 2 ^ (j + 1)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => ⟨0, Nat.le_refl 1, Nat.lt_succ_self 1⟩
  | k + 2, _ =>
    match shell_exists (k + 1) (Nat.succ_pos k) with
    | ⟨j, hlo, hhi⟩ =>
      match Nat.lt_or_ge (k + 2) (2 ^ (j + 1)) with
      | Or.inl hlt => ⟨j, Nat.le_trans hlo (Nat.le_succ (k + 1)), hlt⟩
      | Or.inr hge =>
        have e : k + 2 = 2 ^ (j + 1) := Nat.le_antisymm (Nat.succ_le_of_lt hhi) hge
        ⟨j + 1, Nat.le_of_eq e.symm, by
          rw [e, pow2_succ (j + 1)]
          exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (pow2_le (Nat.zero_le (j + 1))))⟩

/-- **Uniqueness of the shell.** -/
theorem shell_unique {k i j : Nat} (hi1 : 2 ^ i ≤ k) (hi2 : k < 2 ^ (i + 1)) (hj1 : 2 ^ j ≤ k) (hj2 : k < 2 ^ (j + 1)) :
    i = j :=
  match Nat.lt_or_ge i j with
  | Or.inl h => absurd (Nat.lt_of_lt_of_le hi2 (Nat.le_trans (pow2_le (Nat.succ_le_of_lt h)) hj1)) (Nat.lt_irrefl k)
  | Or.inr h =>
    match Nat.lt_or_ge j i with
    | Or.inl h' => absurd (Nat.lt_of_lt_of_le hj2 (Nat.le_trans (pow2_le (Nat.succ_le_of_lt h')) hi1)) (Nat.lt_irrefl k)
    | Or.inr h' => Nat.le_antisymm h' h

/-- **Shell of a triad output.** If |k| ≤ |p| + |q| with p in shell a, q in shell b (a ≤ b) and k in shell j,
    then j ≤ b + 1: the output is at most one shell above the larger source. -/
theorem shell_out_le {k p q a b j : Nat} (hk : k ≤ p + q) (hp : p < 2 ^ (a + 1)) (hq : q < 2 ^ (b + 1)) (hab : a ≤ b)
    (hj : 2 ^ j ≤ k) : j ≤ b + 1 :=
  match Nat.lt_or_ge (b + 1) j with
  | Or.inl h =>
    absurd (Nat.lt_of_le_of_lt hj (out_lt hk hp hq (Nat.succ_le_succ hab)))
      (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' (pow2_le (Nat.succ_le_of_lt h))))
  | Or.inr h => h

end ShellIndex

#print axioms ShellIndex.shell_exists
#print axioms ShellIndex.shell_unique
#print axioms ShellIndex.shell_out_le
