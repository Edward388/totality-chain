/-
  lang/GalCohQInv — LGL Shimura step E4 (units of a quadratic extension). In R(√d) (lang/GalCohH90Q, lang/GalCohQNorm):
      N(a) t = 1   ⇒   a · (t conj a) = 1                                                          (inv_of_norm)
      a b = 1      ⇒   N(a) N(b) = 1                                                               (norm_of_inv)
  so a is a unit of R(√d) exactly when N(a) is a unit of R, with inverse conj(a)/N(a): L^× = N^(−1)(R^×), the group on
  which the cohomology H^1(Z/2, L^×) of lang/GalCohH90Q, lang/GalCohQCob is computed.
    inv_of_norm, norm_of_inv
  Lean 4 core plus lang/GalCohQNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohQNorm

namespace GalCohQInv

open DetChain LibRing GalCohH90Q GalCohQNorm

section
variable {R : Type} (K : CRing R)

/-- **N(a) t = 1 ⇒ a · (t conj a) = 1.** -/
theorem inv_of_norm (d u v t : R) (ht : K.mul (qnorm K d (u, v)) t = K.one) :
    qmul K d (u, v) (K.mul t u, K.mul t (K.neg v)) = (K.one, K.zero) := by
  have ht' : K.mul (K.add (K.mul u u) (K.neg (K.mul d (K.mul v v)))) t = K.one := ht
  have h1 : K.add (K.mul u (K.mul t u)) (K.mul d (K.mul v (K.mul t (K.neg v)))) = K.one := by
    have e : K.add (K.mul u (K.mul t u)) (K.mul d (K.mul v (K.mul t (K.neg v))))
        = K.mul (K.add (K.mul u u) (K.neg (K.mul d (K.mul v v)))) t := by lib_ring
    rw [e, ht']
  have h2 : K.add (K.mul u (K.mul t (K.neg v))) (K.mul v (K.mul t u)) = (K.zero : R) := by lib_ring
  show (K.add (K.mul u (K.mul t u)) (K.mul d (K.mul v (K.mul t (K.neg v)))), K.add (K.mul u (K.mul t (K.neg v))) (K.mul v (K.mul t u)))
    = (K.one, K.zero)
  rw [h1, h2]

/-- **a b = 1 ⇒ N(a) N(b) = 1.** -/
theorem norm_of_inv (d u v p w : R) (h : qmul K d (u, v) (p, w) = (K.one, K.zero)) :
    K.mul (qnorm K d (u, v)) (qnorm K d (p, w)) = K.one := by
  rw [← norm_mul K d u v p w, h]
  show K.add (K.mul K.one K.one) (K.neg (K.mul d (K.mul K.zero K.zero))) = K.one
  lib_ring

end

end GalCohQInv

#print axioms GalCohQInv.inv_of_norm
#print axioms GalCohQInv.norm_of_inv
