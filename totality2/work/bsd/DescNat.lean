/-
  bsd/DescNat.lean — T39 goal G906a4-3d (glue): the descent with the squared-height step in natural numbers.
  If every non-torsion point P of measure μ(P) > B has a non-torsion half R with μ(R)² ≤ K·μ(P), K ≤ B, and no
  non-torsion point has μ ≤ B (finite box), then there is no non-torsion point. (μ = H², the step is
  bsd/DescCase + DescComb: H(R)⁴ ≤ K·H(P)².)
    sq_drop       x² ≤ K·y, K + 1 ≤ y  ⇒  x < y
    descent       the statement above (bsd/DescInd.no_bad)
  Lean 4 core plus bsd/DescInd.
-/
import bsd.DescInd

namespace DescNat

theorem sq_drop (x y K : Nat) (h1 : x * x ≤ K * y) (h2 : K + 1 ≤ y) : x < y :=
  match Nat.lt_or_ge x y with
  | Or.inl h => h
  | Or.inr h => by
    have a : y * y ≤ x * x := Nat.mul_le_mul h h
    have hy : 0 < y := Nat.lt_of_lt_of_le (Nat.succ_pos K) h2
    have b : K * y < (K + 1) * y := by
      rw [Nat.succ_mul]
      exact Nat.lt_add_of_pos_right hy
    have c : (K + 1) * y ≤ y * y := Nat.mul_le_mul_right y h2
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans a h1) (Nat.lt_of_lt_of_le b c)) (Nat.lt_irrefl _)

/-- **Descent with a squared-height step.** -/
theorem descent {α : Type} (μ : α → Nat) (NT : α → Prop) (K B : Nat) (hKB : K ≤ B)
    (half : ∀ P, NT P → B < μ P → ∃ R, NT R ∧ μ R * μ R ≤ K * μ P)
    (box : ∀ Q, NT Q → μ Q ≤ B → False) (P : α) : ¬ NT P :=
  DescInd.no_bad μ NT B (fun P hP hB =>
    match half P hP hB with
    | ⟨R, hR, hle⟩ => ⟨R, hR, sq_drop (μ R) (μ P) K hle (Nat.le_trans (Nat.succ_le_succ hKB) hB)⟩) box P

end DescNat

#print axioms DescNat.sq_drop
#print axioms DescNat.descent
