/-
  hodge/CauchyBnd.lean — HODGE goal HC-T3c0 (Cauchy tools for complex numbers): a complex Cauchy number is
  bounded: there is B >= 0 with |z(n)|^2 <= 2 B^2 for every approximation index n (lib/CauchyMul.bounded on the
  real and imaginary parts, hodge/CauchyBr). Used to choose the radius in the continuity of form coefficients.
    sq_of_close    |x - 0| <= B  gives  x^2 <= B^2
    cauchy_bnd     the statement
  Lean 4 core plus hodge/CauchyOps. Proofs by hand.
-/
import hodge.CauchyOps

namespace CauchyBnd
open Open.HodgeF LibRat Open.RQ LibRing LibCauchy

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sq_of_close (x B : Q) (h : Close ratR ratPos B x ratR.zero) : ratPos.nn (A (M B B) (N (M x x))) :=
  CauchyBr.sq_le_of x B (PpLip.nn_eq (by lib_ring) (h.1 : ratPos.nn (A B (N (A x (N ratR.zero))))))
    (PpLip.nn_eq (by lib_ring) (h.2 : ratPos.nn (A B (N (A ratR.zero (N x))))))

/-- **A complex Cauchy number is bounded.** -/
theorem cauchy_bnd (z : CR) (hz : CauchyC z) :
    ∃ B : Q, ratPos.nn B ∧ ∀ n, ratPos.nn (A (A (M B B) (M B B)) (N (gnorm2 (z n)))) := by
  obtain ⟨B1, h1, b1⟩ := bounded ratR ratPos ratOF CauchyOps.one_ne (CauchyBr.cauchy_re z hz)
  obtain ⟨B2, h2, b2⟩ := bounded ratR ratPos ratOF CauchyOps.one_ne (CauchyBr.cauchy_im z hz)
  refine ⟨A B1 B2, ratPos.nn_add _ _ h1 h2, fun n => ?_⟩
  have s1 := sq_of_close _ _ (b1 n)
  have s2 := sq_of_close _ _ (b2 n)
  show ratPos.nn (A (A (M (A B1 B2) (A B1 B2)) (M (A B1 B2) (A B1 B2)))
    (N (A (M (z n).1 (z n).1) (M (z n).2 (z n).2))))
  generalize (z n).1 = x at s1 ⊢
  generalize (z n).2 = y at s2 ⊢
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ s1 s2)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h2 (ratPos.nn_add _ _ (ratPos.nn_add _ _ h1 h1) h2))
      (ratPos.nn_mul _ _ h1 (ratPos.nn_add _ _ (ratPos.nn_add _ _ h2 h2) h1))))

end CauchyBnd

#print axioms CauchyBnd.sq_of_close
#print axioms CauchyBnd.cauchy_bnd
