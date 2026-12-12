/-
  ym/GaussH0 — T45, H0 step 10: the normalised sphere functional on all polynomials of ℝ⁴.

    rot_inv_poly     G(p ∘ O) = G(p) for every polynomial p (term list of exponent length n), O orthonormal
    bi_inv_poly      G(p ∘ L_q) = G(p ∘ R_q) = G(p) for unit quaternions q
    sphere_consist   G(Q |x|²) · G(|x|^{2k}) = G(Q) · G(|x|^{2k+2}) for Q homogeneous of degree 2k on ℝ⁴,
                     so S(Q) = G(Q)/G(|x|^{2k}) does not change when Q is multiplied by |x|² (= 1 on S³):
                     S is a well-defined, normalised, SU(2)-bi-invariant functional on polynomial functions on S³.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussSphere

namespace GaussH0

open SU2Char SU2CharExp Gauss GaussPoly GaussSubst GaussRot GaussQuat GaussSphere

variable {R : Type} (K : DetChain.CRing R)

theorem rot_inv_poly (n : Nat) (O : Nat → Nat → R) (hO : Orth K n O) :
    ∀ p : List (Term R), LenP n p → Gp K (substP K n O p) = Gp K p
  | [], _ => rfl
  | t :: p, h => by
    show Gp K (scaleT K t.1 (substM K n O 0 t.2) ++ substP K n O p) = K.add (K.mul t.1 (cN K (GM t.2))) (Gp K p)
    rw [Gp_app, Gp_scale, rot_inv K n O hO t.2 h.1, rot_inv_poly n O hO p h.2]

theorem bi_inv_poly (a b c d : R) (hn : nrm K a b c d = K.one) (p : List (Term R)) (hp : LenP 4 p) :
    Gp K (substP K 4 (qL K a b c d) p) = Gp K p ∧ Gp K (substP K 4 (qR K a b c d) p) = Gp K p :=
  ⟨rot_inv_poly K 4 _ (qL_orth K a b c d hn) p hp, rot_inv_poly K 4 _ (qR_orth K a b c d hn) p hp⟩

/-- **Sphere consistency** of the normalisation. -/
theorem sphere_consist (k : Nat) (Q : List (Term R)) (hQ : HomP 4 (2 * k) Q) :
    K.mul (Gp K (mulP K Q (r2 K 4))) (Gp K (powP K 4 (r2 K 4) k))
      = K.mul (Gp K Q) (Gp K (powP K 4 (r2 K 4) (k + 1))) := by
  show _ = K.mul (Gp K Q) (Gp K (mulP K (powP K 4 (r2 K 4) k) (r2 K 4)))
  rw [Gp_mul_r2 K 4 (2 * k) Q hQ, Gp_mul_r2 K 4 (2 * k) _ (hom_pow K 4 k)]
  generalize cN K (2 * k + 4) = c
  generalize Gp K Q = q
  generalize Gp K (powP K 4 (r2 K 4) k) = g
  lib_ring

end GaussH0

#print axioms GaussH0.rot_inv_poly
#print axioms GaussH0.bi_inv_poly
#print axioms GaussH0.sphere_consist
