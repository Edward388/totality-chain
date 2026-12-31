/-
  lang/OrbCentNorm — LGL Shimura step E11 (the centraliser algebra R[C] and its norm). Over any commutative ring, with
  the companion matrix C = [[0, −d], [1, t]] of X^2 − t X + d (lang/OrbCentComp: the centraliser of C is {x I + z C}):
      C^2 = t C − d I                                                                    (cayley)
      (x I + z C)(u I + v C) = (x u − d z v) I + (x v + z u + t z v) C                   (prod_form)
      det (x I + z C) = x^2 + t x z + d z^2 =: N(x, z)                                    (det_form)
      N(x u − d z v, x v + z u + t z v) = N(x, z) N(u, v)                                 (norm_mul)
  so R[C] ≅ R[X]/(X^2 − t X + d) is a commutative algebra whose units are the x I + z C with N(x, z) invertible: over
  F_p the split torus F_p^× × F_p^× or the non-split torus F_(p^2)^× (norm form of F_(p^2)/F_p).
    cayley, prod_form, det_form, norm_mul
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace OrbCentNorm

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **Cayley–Hamilton for the companion matrix, entry by entry.** -/
theorem cayley (t d : R) :
    (K.add (K.mul K.zero K.zero) (K.mul (K.neg d) K.one)) = (K.add (K.mul t K.zero) (K.neg d)) ∧ (K.add (K.mul K.zero (K.neg d)) (K.mul (K.neg d) t)) = (K.mul t (K.neg d)) ∧ (K.add (K.mul K.one K.zero) (K.mul t K.one)) = (K.mul t K.one) ∧ (K.add (K.mul K.one (K.neg d)) (K.mul t t)) = (K.add (K.mul t t) (K.neg d)) :=
  ⟨by lib_ring, by lib_ring, by lib_ring, by lib_ring⟩

/-- **the product of two elements of R[C], entry by entry.** -/
theorem prod_form (t d x z u v : R) :
    (K.add (K.mul x u) (K.mul (K.mul (K.neg d) z) v)) = (K.add (K.mul x u) (K.neg (K.mul d (K.mul z v)))) ∧ (K.add (K.mul x (K.mul (K.neg d) v)) (K.mul (K.mul (K.neg d) z) (K.add u (K.mul t v)))) = (K.mul (K.neg d) (K.add (K.add (K.mul x v) (K.mul z u)) (K.mul t (K.mul z v)))) ∧ (K.add (K.mul z u) (K.mul (K.add x (K.mul t z)) v)) = (K.add (K.add (K.mul x v) (K.mul z u)) (K.mul t (K.mul z v))) ∧ (K.add (K.mul z (K.mul (K.neg d) v)) (K.mul (K.add x (K.mul t z)) (K.add u (K.mul t v)))) = (K.add (K.add (K.mul x u) (K.neg (K.mul d (K.mul z v)))) (K.mul t (K.add (K.add (K.mul x v) (K.mul z u)) (K.mul t (K.mul z v))))) :=
  ⟨by lib_ring, by lib_ring, by lib_ring, by lib_ring⟩

/-- **det (x I + z C) = x^2 + t x z + d z^2.** -/
theorem det_form (t d x z : R) : (K.add (K.mul x (K.add x (K.mul t z))) (K.neg (K.mul (K.mul (K.neg d) z) z))) = (K.add (K.add (K.mul x x) (K.mul t (K.mul x z))) (K.mul d (K.mul z z))) := by
  lib_ring

/-- **the norm form is multiplicative.** -/
theorem norm_mul (t d x z u v : R) : (K.add (K.add (K.mul (K.add (K.mul x u) (K.neg (K.mul d (K.mul z v)))) (K.add (K.mul x u) (K.neg (K.mul d (K.mul z v))))) (K.mul t (K.mul (K.add (K.mul x u) (K.neg (K.mul d (K.mul z v)))) (K.add (K.add (K.mul x v) (K.mul z u)) (K.mul t (K.mul z v)))))) (K.mul d (K.mul (K.add (K.add (K.mul x v) (K.mul z u)) (K.mul t (K.mul z v))) (K.add (K.add (K.mul x v) (K.mul z u)) (K.mul t (K.mul z v)))))) = K.mul (K.add (K.add (K.mul x x) (K.mul t (K.mul x z))) (K.mul d (K.mul z z))) (K.add (K.add (K.mul u u) (K.mul t (K.mul u v))) (K.mul d (K.mul v v))) := by
  lib_ring

end

end OrbCentNorm

#print axioms OrbCentNorm.cayley
#print axioms OrbCentNorm.prod_form
#print axioms OrbCentNorm.det_form
#print axioms OrbCentNorm.norm_mul
