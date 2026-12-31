/-
  lang/GalCohQNorm — LGL Shimura step E4 (the norm of a quadratic extension). In L = R(√d) (pairs (u, v) = u + v√d,
  product and conjugation of lang/GalCohH90Q) the norm N(u, v) = u^2 − d v^2 satisfies
      a · conj(a) = (N a, 0)                                                                        (mul_conj)
      N(a b) = N(a) N(b)                    (Brahmagupta's identity)                               (norm_mul)
      conj(a b) = conj(a) conj(b)                                                                   (conj_mul)
  so N : L^× → R^× is a homomorphism and conjugation is multiplicative: the norm-one group of lang/GalCohH90Q is a
  subgroup, the kernel of N.
    qnorm, mul_conj, norm_mul, conj_mul
  Lean 4 core plus lang/GalCohH90Q; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohH90Q

namespace GalCohQNorm

open DetChain LibRing GalCohH90Q

section
variable {R : Type} (K : CRing R)

/-- N(u + v√d) = u^2 − d v^2. -/
def qnorm (d : R) (a : R × R) : R := K.add (K.mul a.1 a.1) (K.neg (K.mul d (K.mul a.2 a.2)))

/-- **a · conj(a) = N(a).** -/
theorem mul_conj (d u v : R) : qmul K d (u, v) (qconj K (u, v)) = (qnorm K d (u, v), K.zero) := by
  have h1 : K.add (K.mul u u) (K.mul d (K.mul v (K.neg v))) = qnorm K d (u, v) := by
    show _ = K.add (K.mul u u) (K.neg (K.mul d (K.mul v v)))
    lib_ring
  have h2 : K.add (K.mul u (K.neg v)) (K.mul v u) = (K.zero : R) := by lib_ring
  show (K.add (K.mul u u) (K.mul d (K.mul v (K.neg v))), K.add (K.mul u (K.neg v)) (K.mul v u)) = (qnorm K d (u, v), K.zero)
  rw [h1, h2]

/-- **N(a b) = N(a) N(b).** -/
theorem norm_mul (d u v u' v' : R) : qnorm K d (qmul K d (u, v) (u', v')) = K.mul (qnorm K d (u, v)) (qnorm K d (u', v')) := by
  show K.add (K.mul (K.add (K.mul u u') (K.mul d (K.mul v v'))) (K.add (K.mul u u') (K.mul d (K.mul v v'))))
      (K.neg (K.mul d (K.mul (K.add (K.mul u v') (K.mul v u')) (K.add (K.mul u v') (K.mul v u')))))
    = K.mul (K.add (K.mul u u) (K.neg (K.mul d (K.mul v v)))) (K.add (K.mul u' u') (K.neg (K.mul d (K.mul v' v'))))
  lib_ring

/-- **conj(a b) = conj(a) conj(b).** -/
theorem conj_mul (d u v u' v' : R) : qconj K (qmul K d (u, v) (u', v')) = qmul K d (qconj K (u, v)) (qconj K (u', v')) := by
  have h1 : K.add (K.mul u u') (K.mul d (K.mul v v')) = K.add (K.mul u u') (K.mul d (K.mul (K.neg v) (K.neg v'))) := by lib_ring
  have h2 : K.neg (K.add (K.mul u v') (K.mul v u')) = K.add (K.mul u (K.neg v')) (K.mul (K.neg v) u') := by lib_ring
  show (K.add (K.mul u u') (K.mul d (K.mul v v')), K.neg (K.add (K.mul u v') (K.mul v u')))
    = (K.add (K.mul u u') (K.mul d (K.mul (K.neg v) (K.neg v'))), K.add (K.mul u (K.neg v')) (K.mul (K.neg v) u'))
  rw [h1, h2]

end

end GalCohQNorm

#print axioms GalCohQNorm.qnorm
#print axioms GalCohQNorm.mul_conj
#print axioms GalCohQNorm.norm_mul
#print axioms GalCohQNorm.conj_mul
