/-
  hodge/MailletLin1.lean — T41 cycle 2016 (goal G865d): the inhomogeneous form of MailletLin.kernel_zero, for
  rank-(n−1) certificates. If every row of A has length n and the rows of B combine the rows of A to d times the
  identity, then A g = c with |g| = n forces d·g = B c:
    kernel_affine   mv A g = c  ⇒  smul d g = mv B c.
  Use (G865d): with A the balance equations of F′_p on n − 1 columns, restricted to x ≠ ℓ, and c = −v_ℓ·(row ℓ),
  the indicator of a balanced subset is fixed by v_ℓ ∈ {0, 1}: only ∅ and (when balanced) the full set.
  Lean 4 core, hand proofs, no axioms.
-/
import hodge.MailletLin

namespace MailletLin1
open LibInt MailletLin

theorem kernel_affine (n : Nat) (d : Int) (A B : List (List Int))
    (hA : allLen n A = true) (hc : lcs n B A = sid d n)
    (g : List Int) (hg : g.length = n) (c : List Int) (h : mv A g = c) : smul d g = mv B c := by
  have h1 : mv B (mv A g) = smul d g := by rw [mv_mv n A g hA, hc, mv_sid d n g hg]
  rw [h] at h1
  exact h1.symm

end MailletLin1

#print axioms MailletLin1.kernel_affine
