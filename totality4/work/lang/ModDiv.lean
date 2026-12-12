/-
  lang/ModDiv — T49 (O3') (iii): **dividing a congruence mod N by a nonzero integer**, coefficient form.
  X(b) = c·Y(b) + s₁ and X(b) = c·D(b) + s₂ for every b, c ≠ 0 ⇒ Y(b) = D(b) + t for every b (t = Y(b₀) − D(b₀)).
  Used with c = p^(2(ℓ−2)), X = W·W̄ (W = A B̄ = p^(ℓ−2)u + sN), Y = u ū, D = δ₀: u ū ≡ 1 (mod N).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.IntCancel

namespace ModDiv

theorem mod_div {A : Type} (X Y D : A → Int) (c s₁ s₂ : Int) (hc : c ≠ 0)
    (h1 : ∀ b, X b = c * Y b + s₁) (h2 : ∀ b, X b = c * D b + s₂) (b₀ : A) :
    ∀ b, Y b = D b + (Y b₀ - D b₀) := by
  have hw : ∀ b, c * (Y b - D b) = s₂ - s₁ := fun b => by
    calc c * (Y b - D b) = (c * Y b + s₁) - (c * D b + s₂) + (s₂ - s₁) := by lib_int
      _ = X b - X b + (s₂ - s₁) := by rw [← h1 b, ← h2 b]
      _ = s₂ - s₁ := by lib_int
  intro b
  have := IntCancel.const_div (fun b => Y b - D b) c (s₂ - s₁) hc hw b b₀
  calc Y b = D b + (Y b - D b) := by lib_int
    _ = D b + (Y b₀ - D b₀) := by rw [show Y b - D b = Y b₀ - D b₀ from this]

end ModDiv

#print axioms ModDiv.mod_div
