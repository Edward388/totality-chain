/-
  lang/OrbSquare — LGL Shimura step E11: completing the square, the algebraic step that turns the count of roots of
  the characteristic polynomial X^2 − t X + d into the count of square roots of its discriminant (lang/OrbCount2):
      a (t − a) = d  ⟹  (2 a − t)^2 = t^2 − 4 d                                                    (root_to_sq)
      (2 a − t)^2 = t^2 − 4 d  ⟹  a (t − a) = d     when 2 is invertible (2 i = 1)                   (sq_to_root)
  in every commutative ring, so for odd p the map a ↦ 2 a − t is a bijection between the two sets.
    sq_expand, root_to_sq, sq_to_root
  Lean 4 core plus lang/FrobCurveN (ring setting and lib_ring); proofs by rewriting and lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace OrbSquare

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **(2 a − t)^2 = t^2 − 4 a (t − a).** -/
theorem sq_expand (t a : R) : (K.mul (K.add (K.mul (K.add K.one K.one) a) (K.neg t)) (K.add (K.mul (K.add K.one K.one) a) (K.neg t))) = K.add (K.mul t t) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul a (K.add t (K.neg a))))) := by
  lib_ring

/-- **A root a of X^2 − t X + d gives a square root 2 a − t of t^2 − 4 d.** -/
theorem root_to_sq (t d a : R) (h1 : (K.mul a (K.add t (K.neg a))) = d) : (K.mul (K.add (K.mul (K.add K.one K.one) a) (K.neg t)) (K.add (K.mul (K.add K.one K.one) a) (K.neg t))) = (K.add (K.mul t t) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) d))) := by
  rw [sq_expand K t a, h1]

/-- **Conversely, when 2 is invertible, a square root 2 a − t of t^2 − 4 d gives a root a.** -/
theorem sq_to_root (t d a i : R) (hi : K.mul (K.add K.one K.one) i = K.one) (h2 : (K.mul (K.add (K.mul (K.add K.one K.one) a) (K.neg t)) (K.add (K.mul (K.add K.one K.one) a) (K.neg t))) = (K.add (K.mul t t) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) d)))) : (K.mul a (K.add t (K.neg a))) = d := by
  have e : (K.mul a (K.add t (K.neg a))) = K.mul (K.mul (K.mul (K.add K.one K.one) i) (K.mul (K.add K.one K.one) i)) (K.mul a (K.add t (K.neg a))) := by
    rw [hi]
    lib_ring
  have e2 : K.mul (K.mul (K.mul (K.add K.one K.one) i) (K.mul (K.add K.one K.one) i)) (K.mul a (K.add t (K.neg a)))
      = K.mul (K.mul i i) (K.add (K.mul t t) (K.neg (K.mul (K.add (K.mul (K.add K.one K.one) a) (K.neg t)) (K.add (K.mul (K.add K.one K.one) a) (K.neg t))))) := by
    lib_ring
  rw [e, e2, h2]
  have e3 : K.mul (K.mul i i) (K.add (K.mul t t) (K.neg (K.add (K.mul t t) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) d)))))
      = K.mul (K.mul (K.mul (K.add K.one K.one) i) (K.mul (K.add K.one K.one) i)) d := by
    lib_ring
  rw [e3, hi]
  lib_ring

end

end OrbSquare

#print axioms OrbSquare.sq_expand
#print axioms OrbSquare.root_to_sq
#print axioms OrbSquare.sq_to_root
