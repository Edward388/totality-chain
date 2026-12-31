/-
  lang/OrbCentComp — LGL Shimura step E11 (orbit–centraliser for every regular class). Over any commutative ring, with
  the companion matrix C = [[0, −d], [1, t]] of X^2 − t X + d and M = [[x, y], [z, w]]:
      M C = C M  ⇒  y = −d z and w = x + t z, i.e. M = x I + z C                         (cent_y, cent_w)
      x I + z C commutes with C                                                            (poly_comm)
  so the centraliser of a regular element is the algebra R[C] = R[X]/(X^2 − t X + d); over F_p it is F_p × F_p
  (split, the torus of lang/OrbCentDiag) or F_(p^2) (non-split), with unit groups of order (p − 1)^2 and p^2 − 1, and
  the class sizes p (p + 1) and p (p − 1) of lang/OrbClassCnt are |GL_2(F_p)| divided by these.
    cent_y, cent_w, poly_comm
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace OrbCentComp

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **the (1, 1) entries of M C = C M give y = −d z.** -/
theorem cent_y (d x y z : R) (h : (K.add (K.mul x K.zero) (K.mul y K.one)) = (K.add (K.mul K.zero x) (K.mul (K.neg d) z))) : y = K.mul (K.neg d) z := by
  have e1 : y = (K.add (K.mul x K.zero) (K.mul y K.one)) := by lib_ring
  have e2 : (K.add (K.mul K.zero x) (K.mul (K.neg d) z)) = K.mul (K.neg d) z := by lib_ring
  exact e1.trans (h.trans e2)

/-- **the (2, 1) entries of M C = C M give w = x + t z.** -/
theorem cent_w (t x z w : R) (h : (K.add (K.mul z K.zero) (K.mul w K.one)) = (K.add (K.mul K.one x) (K.mul t z))) : w = K.add x (K.mul t z) := by
  have e1 : w = (K.add (K.mul z K.zero) (K.mul w K.one)) := by lib_ring
  have e2 : (K.add (K.mul K.one x) (K.mul t z)) = K.add x (K.mul t z) := by lib_ring
  exact e1.trans (h.trans e2)

/-- **x I + z C commutes with C, entry by entry.** -/
theorem poly_comm (t d x z : R) :
    (K.add (K.mul x K.zero) (K.mul (K.mul (K.neg d) z) K.one)) = (K.add (K.mul K.zero x) (K.mul (K.neg d) z)) ∧ (K.add (K.mul x (K.neg d)) (K.mul (K.mul (K.neg d) z) t)) = (K.add (K.mul K.zero (K.mul (K.neg d) z)) (K.mul (K.neg d) (K.add x (K.mul t z)))) ∧ (K.add (K.mul z K.zero) (K.mul (K.add x (K.mul t z)) K.one)) = (K.add (K.mul K.one x) (K.mul t z)) ∧ (K.add (K.mul z (K.neg d)) (K.mul (K.add x (K.mul t z)) t)) = (K.add (K.mul K.one (K.mul (K.neg d) z)) (K.mul t (K.add x (K.mul t z)))) :=
  ⟨by lib_ring, by lib_ring, by lib_ring, by lib_ring⟩

end

end OrbCentComp

#print axioms OrbCentComp.cent_y
#print axioms OrbCentComp.cent_w
#print axioms OrbCentComp.poly_comm
