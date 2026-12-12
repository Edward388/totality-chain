/-
  T200. found/Finitism — finitism as a point: Tait's thesis identifies
  finitist functions with the primitive recursive ones (PRA); the
  ultrafinitist point drops totality of iteration (cited).
  * Multiplication is primitive recursive, built on addition (T81), with
    the expected values: the finitist arithmetic is closed under the core's
    induction on ℕ (T59) used only through PR schemes.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Recursive

namespace Found

namespace Rec

/-- mul(0, y) = 0, mul(n+1, y) = add(mul(n, y), y) -/
def mulPR : PR := .prec .zero (.comp addPR [.proj 1, .proj 2])

theorem mul_correct (y : Nat) : ∀ n, eval mulPR [n, y] = n * y
  | 0 => (Nat.zero_mul y).symm
  | n + 1 => by
    show precIter (eval .zero) (eval (.comp addPR [.proj 1, .proj 2])) (n + 1) [y] = (n + 1) * y
    show eval addPR [precIter (eval .zero) (eval (.comp addPR [.proj 1, .proj 2])) n [y], y] = _
    have ih : precIter (eval .zero) (eval (.comp addPR [.proj 1, .proj 2])) n [y] = n * y := mul_correct y n
    rw [ih, add_correct, Nat.succ_mul]

end Rec

end Found

#print axioms Found.Rec.mul_correct
