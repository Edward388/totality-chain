/-
  hodge/LcsSplit.lean — T41 (goal G865f, tool): splitting a large rank certificate B·A = d·I into row blocks, so that
  each block is a separate rfl check:
    lcs_append   lcs n (B₁ ++ B₂) A = lcs n B₁ A ++ lcs n B₂ A,
    cert_split   lcs n B₁ A = S₁, lcs n B₂ A = S₂, S₁ ++ S₂ = S  ⇒  lcs n (B₁ ++ B₂) A = S.
  Lean 4 core plus hodge/MailletLin.
-/
import hodge.MailletLin

namespace LcsSplit
open MailletLin

theorem lcs_append (n : Nat) (A : List (List Int)) : ∀ B₁ B₂ : List (List Int),
    lcs n (B₁ ++ B₂) A = lcs n B₁ A ++ lcs n B₂ A
  | [], _ => rfl
  | b :: bs, B₂ => by
    show lc n b A :: lcs n (bs ++ B₂) A = lc n b A :: (lcs n bs A ++ lcs n B₂ A)
    rw [lcs_append n A bs B₂]

theorem cert_split (n : Nat) (A B₁ B₂ S₁ S₂ S : List (List Int)) (h₁ : lcs n B₁ A = S₁) (h₂ : lcs n B₂ A = S₂)
    (h : S₁ ++ S₂ = S) : lcs n (B₁ ++ B₂) A = S := by
  rw [lcs_append, h₁, h₂, h]

end LcsSplit

#print axioms LcsSplit.lcs_append
#print axioms LcsSplit.cert_split
