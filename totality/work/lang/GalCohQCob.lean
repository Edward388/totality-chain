/-
  lang/GalCohQCob — LGL Shimura step E4 (the converse of Hilbert 90 for a quadratic extension). In R(√d)
  (lang/GalCohH90Q, lang/GalCohQNorm):
      N(conj a) = N(a)                                                                              (norm_conj)
      a · conj(b) = b,  N(b) t = 1   ⇒   N(a) = 1                                                    (cob_norm)
  so a coboundary b / conj(b) has norm one; with lang/GalCohH90Q (every norm-one a is such a quotient) this identifies
  the norm-one group with the coboundaries: H^1(Z/2, L^×) = 1.
    norm_conj, cob_norm
  Lean 4 core plus lang/GalCohQNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohQNorm

namespace GalCohQCob

open DetChain LibRing GalCohH90Q GalCohQNorm

section
variable {R : Type} (K : CRing R)

/-- **N(conj a) = N(a).** -/
theorem norm_conj (d u v : R) : qnorm K d (qconj K (u, v)) = qnorm K d (u, v) := by
  show K.add (K.mul u u) (K.neg (K.mul d (K.mul (K.neg v) (K.neg v)))) = K.add (K.mul u u) (K.neg (K.mul d (K.mul v v)))
  lib_ring

/-- **a · conj(b) = b with N(b) a unit forces N(a) = 1.** -/
theorem cob_norm (d u v p w t : R) (h : qmul K d (u, v) (qconj K (p, w)) = (p, w))
    (ht : K.mul (qnorm K d (p, w)) t = K.one) : qnorm K d (u, v) = K.one := by
  have h1 : K.mul (qnorm K d (u, v)) (qnorm K d (p, w)) = qnorm K d (p, w) := by
    have e := norm_mul K d u v p (K.neg w)
    have e2 : qnorm K d (p, K.neg w) = qnorm K d (p, w) := norm_conj K d p w
    have e3 : qmul K d (u, v) (p, K.neg w) = (p, w) := h
    rw [e3, e2] at e
    exact e.symm
  have e4 : qnorm K d (u, v) = K.mul (K.mul (qnorm K d (u, v)) (qnorm K d (p, w))) t := by
    have e5 : K.mul (K.mul (qnorm K d (u, v)) (qnorm K d (p, w))) t = K.mul (qnorm K d (u, v)) (K.mul (qnorm K d (p, w)) t) := by
      lib_ring
    rw [e5, ht]
    lib_ring
  rw [e4, h1, ht]

end

end GalCohQCob

#print axioms GalCohQCob.norm_conj
#print axioms GalCohQCob.cob_norm
