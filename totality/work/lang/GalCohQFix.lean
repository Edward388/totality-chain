/-
  lang/GalCohQFix — LGL Shimura step E4 (the Galois group of a quadratic extension and its fixed ring). In R(√d)
  (lang/GalCohH90Q) conjugation is an involution, and when 2 is invertible its fixed elements are exactly R:
      conj(conj a) = a                                                                              (conj_conj)
      conj(u, v) = (u, v),  2 t = 1   ⇒   v = 0                                                     (fix_real)
      N(u, 0) = u^2                                                                                 (norm_real)
  so H^0(Z/2, L) = R, and the norms of elements of R are the squares (the trivial part of Ĥ^0(Z/2, L^×) = R^×/N L^×).
    conj_conj, fix_real, norm_real
  Lean 4 core plus lang/GalCohQNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohQNorm

namespace GalCohQFix

open DetChain LibRing GalCohH90Q GalCohQNorm

section
variable {R : Type} (K : CRing R)

/-- **conjugation is an involution.** -/
theorem conj_conj (u v : R) : qconj K (qconj K (u, v)) = (u, v) := by
  have h : K.neg (K.neg v) = v := by lib_ring
  show (u, K.neg (K.neg v)) = (u, v)
  rw [h]

/-- **a conjugation-fixed element lies in R (2 invertible).** -/
theorem fix_real (u v t : R) (ht : K.mul (K.add K.one K.one) t = K.one) (h : qconj K (u, v) = (u, v)) : v = K.zero := by
  have h1 : K.neg v = v := congrArg Prod.snd h
  have e : v = K.mul t (K.add v (K.neg (K.neg v))) := by
    have e1 : K.mul t (K.add v (K.neg (K.neg v))) = K.mul (K.mul (K.add K.one K.one) t) v := by lib_ring
    rw [e1, ht]
    lib_ring
  rw [e, h1]
  lib_ring

/-- **N(u, 0) = u^2.** -/
theorem norm_real (d u : R) : qnorm K d (u, K.zero) = K.mul u u := by
  show K.add (K.mul u u) (K.neg (K.mul d (K.mul K.zero K.zero))) = K.mul u u
  lib_ring

end

end GalCohQFix

#print axioms GalCohQFix.conj_conj
#print axioms GalCohQFix.fix_real
#print axioms GalCohQFix.norm_real
