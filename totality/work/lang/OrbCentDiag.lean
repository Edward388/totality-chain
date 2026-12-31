/-
  lang/OrbCentDiag — LGL Shimura step E11 (orbit–centraliser, the split regular class). Over any commutative ring,
  for D = diag(a, b) with a − b invertible (e (a − b) = 1) and M = [[x, y], [z, w]]:
      M D = D M  ⇒  y = 0 and z = 0                                                     (cent_y, cent_z)
      every diagonal M commutes with D                                                   (diag_comm)
  so the centraliser of a split regular semisimple element is the diagonal torus T; over F_p its order is (p − 1)^2,
  and |GL_2(F_p)| / |T| = p (p + 1) is the class size p^2 + p χ(t^2 − 4d) with χ = 1 of lang/OrbClassCnt.
    cent_y, cent_z, diag_comm
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace OrbCentDiag

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **the (1, 2) entry of a matrix commuting with diag(a, b), a − b invertible, is 0.** -/
theorem cent_y (a b e y : R) (he : K.mul e (K.add a (K.neg b)) = K.one) (h : K.mul y b = K.mul a y) : y = K.zero := by
  have e1 : K.mul (K.mul e (K.add a (K.neg b))) y = K.mul e (K.add (K.mul a y) (K.neg (K.mul y b))) := by lib_ring
  rw [he, h] at e1
  have e2 : y = K.mul K.one y := by lib_ring
  have e3 : K.mul e (K.add (K.mul a y) (K.neg (K.mul a y))) = K.zero := by lib_ring
  exact e2.trans (e1.trans e3)

/-- **the (2, 1) entry of a matrix commuting with diag(a, b), a − b invertible, is 0.** -/
theorem cent_z (a b e z : R) (he : K.mul e (K.add a (K.neg b)) = K.one) (h : K.mul z a = K.mul b z) : z = K.zero := by
  have e1 : K.mul (K.mul e (K.add a (K.neg b))) z = K.mul e (K.add (K.mul z a) (K.neg (K.mul b z))) := by lib_ring
  rw [he, h] at e1
  have e2 : z = K.mul K.one z := by lib_ring
  have e3 : K.mul e (K.add (K.mul b z) (K.neg (K.mul b z))) = K.zero := by lib_ring
  exact e2.trans (e1.trans e3)

/-- **diagonal matrices commute with diag(a, b): the entries x a = a x, w b = b w.** -/
theorem diag_comm (a b x w : R) : K.mul x a = K.mul a x ∧ K.mul w b = K.mul b w :=
  ⟨K.mul_comm x a, K.mul_comm w b⟩

end

end OrbCentDiag

#print axioms OrbCentDiag.cent_y
#print axioms OrbCentDiag.cent_z
#print axioms OrbCentDiag.diag_comm
