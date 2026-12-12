/-
  ns/ShellBudget — G859c2-s6g-sum: a band budget from shell budgets. If the zero mode is bounded by b₀ and every dyadic
  shell sum Σ_{i < 2^j} f (2^j + i) is bounded by B j, then the whole band is bounded by b₀ + Σ_{j<J} B j:
      Σ_{i < 2^J} f i ≤ b₀ + Σ_{j<J} B j,
  over any cone (ordered ring). Together with ns/ShellBound (each shell ≤ the band) this makes the band budget and the
  family of shell budgets interchangeable (up to the number of shells).
    sum_le, band_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import ns.ShellSplit
import ns.DyadicLarge

namespace ShellBudget
open DetChain NSChain LibRing ShellSplit DyadicLarge

variable {R : Type} (K : CRing R)

/-- Termwise bounds add up. -/
theorem sum_le (P : Cone K) (f g : Nat → R) (h : ∀ n, Le K P (f n) (g n)) :
    ∀ M, Le K P (sumN K f M) (sumN K g M)
  | 0 => le_refl' K P K.zero
  | M + 1 => le_add' K P _ _ _ _ (sum_le P f g h M) (h M)

/-- Band budget from shell budgets. -/
theorem band_le (P : Cone K) (f : Nat → R) (b0 : R) (B : Nat → R) (h0 : Le K P (f 0) b0)
    (hB : ∀ j, Le K P (sumN K (fun i => f (2 ^ j + i)) (2 ^ j)) (B j)) (J : Nat) :
    Le K P (sumN K f (2 ^ J)) (K.add b0 (sumN K B J)) := by
  rw [shell_split K f J]
  exact le_add' K P _ _ _ _ h0 (sum_le K P _ _ hB J)

end ShellBudget

#print axioms ShellBudget.sum_le
#print axioms ShellBudget.band_le
