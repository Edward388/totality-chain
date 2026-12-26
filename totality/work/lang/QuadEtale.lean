/-
  lang/QuadEtale — LGL Shimura step, piece E1 (a quadratic algebra is étale exactly when its discriminant is a unit,
  the "if" direction with explicit certificate). In a commutative ring P with a derivation D (D(xy) = D x · y + x · D y,
  additive), take x with D x = 1 and constants b, c (D b = D c = 0). For f = x² + b x + c:
      D f = 2 x + b                                                      (deriv_quad)
      −4 f + (2 x + b)² = b² − 4 c                                        (disc_id)
      u (b² − 4c) = 1  ⇒  (−4u) f + (u (2x + b)) D f = 1, so f is étale     (quad_etale, lang/EtaleAlg.Etale)
      r + s = −b, r s = c  ⇒  (r − s)² = b² − 4c                          (root_diff: the discriminant is the
                                                                           square of the difference of the roots)
    deriv_quad, disc_id, quad_etale, root_diff
  Lean 4 core plus lang/EtaleAlg; proofs by hand (lib_ring), no axioms.
-/
import lang.EtaleAlg

namespace QuadEtale

open DetChain LibRing EtaleAlg

section
variable {P : Type} (K : CRing P)

/-- **D (x² + b x + c) = 2x + b.** -/
theorem deriv_quad (D : P → P) (hDa : ∀ y z, D (K.add y z) = K.add (D y) (D z))
    (hDm : ∀ y z, D (K.mul y z) = K.add (K.mul (D y) z) (K.mul y (D z)))
    (x b c : P) (hx : D x = K.one) (hb : D b = K.zero) (hc : D c = K.zero) :
    D (K.add (K.add (K.mul x x) (K.mul b x)) c) = K.add (K.add x x) b := by
  rw [hDa, hDa, hDm, hDm, hx, hb, hc]
  lib_ring

/-- **−4 f + (2x + b)² = b² − 4c.** -/
theorem disc_id (x b c : P) :
    K.add (K.mul (K.neg (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.add (K.add (K.mul x x) (K.mul b x)) c))
        (K.mul (K.add (K.add x x) b) (K.add (K.add x x) b))
      = K.add (K.mul b b) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c)) := by
  lib_ring

/-- **a unit discriminant gives an étale certificate.** -/
theorem quad_etale (D : P → P) (hDa : ∀ y z, D (K.add y z) = K.add (D y) (D z))
    (hDm : ∀ y z, D (K.mul y z) = K.add (K.mul (D y) z) (K.mul y (D z)))
    (x b c u : P) (hx : D x = K.one) (hb : D b = K.zero) (hc : D c = K.zero)
    (hu : K.mul u (K.add (K.mul b b) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c))) = K.one) :
    Etale K D (K.add (K.add (K.mul x x) (K.mul b x)) c) := by
  refine ⟨K.mul (K.neg (K.add (K.add K.one K.one) (K.add K.one K.one))) u, K.mul u (K.add (K.add x x) b), ?_⟩
  rw [deriv_quad K D hDa hDm x b c hx hb hc]
  have e : K.add (K.mul (K.mul (K.neg (K.add (K.add K.one K.one) (K.add K.one K.one))) u) (K.add (K.add (K.mul x x) (K.mul b x)) c))
      (K.mul (K.mul u (K.add (K.add x x) b)) (K.add (K.add x x) b))
      = K.mul u (K.add (K.mul (K.neg (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.add (K.add (K.mul x x) (K.mul b x)) c))
        (K.mul (K.add (K.add x x) b) (K.add (K.add x x) b))) := by lib_ring
  rw [e, disc_id K x b c, hu]

/-- **(r − s)² = b² − 4c for the roots of x² + b x + c.** -/
theorem root_diff (r s b c : P) (h1 : K.add r s = K.neg b) (h2 : K.mul r s = c) :
    K.mul (K.add r (K.neg s)) (K.add r (K.neg s))
      = K.add (K.mul b b) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) c)) := by
  have hb : b = K.neg (K.add r s) := by rw [h1]; lib_ring
  rw [hb, ← h2]
  lib_ring

end

end QuadEtale

#print axioms QuadEtale.deriv_quad
#print axioms QuadEtale.disc_id
#print axioms QuadEtale.quad_etale
#print axioms QuadEtale.root_diff
