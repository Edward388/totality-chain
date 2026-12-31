/-
  lang/FrobFunEq2 — LGL Shimura step E9 (genus 2: the functional equation from the Weil pairing of the roots). If the
  four Frobenius roots pair off as a c = q and b d = q (the roots come in pairs α, q/α, as for the Frobenius of a genus 2
  Jacobian, lang/WeilPairDet), then
      e3 = q e1,   e4 = q^2                                                                      (fe_e3, fe_e4)
  so the characteristic polynomial X^4 − e1 X^3 + e2 X^2 − q e1 X + q^2 is determined by e1 and e2, i.e. by N_1 and N_2
  (lang/FrobPow4, lang/FrobZeta2), and the zeta function satisfies Z(1/(q T)) = q^(1−g) T^(2−2g) Z(T) with g = 2.
    al3, al4, z3, fe_e3, fe_e4
  Lean 4 core plus lang/FrobPow4; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobPow4

namespace FrobFunEq2

open DetChain LibRing FrobPow4

section
variable {R : Type} (K : CRing R)

theorem al3 (a b c d q : R) : e3 K a b c d = K.add (K.mul q (e1 K a b c d))
    (K.add (K.mul (K.add (K.mul a c) (K.neg q)) (K.add b d)) (K.mul (K.add (K.mul b d) (K.neg q)) (K.add a c))) := by
  show K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)
    = K.add (K.mul q (K.add (K.add (K.add a b) c) d))
      (K.add (K.mul (K.add (K.mul a c) (K.neg q)) (K.add b d)) (K.mul (K.add (K.mul b d) (K.neg q)) (K.add a c)))
  lib_ring

theorem al4 (a b c d : R) : e4 K a b c d = K.mul (K.mul a c) (K.mul b d) := by
  show K.mul (K.mul (K.mul a b) c) d = K.mul (K.mul a c) (K.mul b d)
  lib_ring

theorem z3 (q x y : R) : K.add (K.mul q x) (K.add (K.mul (K.add q (K.neg q)) y) (K.mul (K.add q (K.neg q)) (K.add x (K.neg y))))
    = K.mul q x := by lib_ring

/-- **e3 = q e1.** -/
theorem fe_e3 (a b c d q : R) (hac : K.mul a c = q) (hbd : K.mul b d = q) : e3 K a b c d = K.mul q (e1 K a b c d) := by
  rw [al3 K a b c d q, hac, hbd]
  have e : K.add a c = K.add (e1 K a b c d) (K.neg (K.add b d)) := by
    show K.add a c = K.add (K.add (K.add (K.add a b) c) d) (K.neg (K.add b d))
    lib_ring
  rw [e]
  exact z3 K q (e1 K a b c d) (K.add b d)

/-- **e4 = q^2.** -/
theorem fe_e4 (a b c d q : R) (hac : K.mul a c = q) (hbd : K.mul b d = q) : e4 K a b c d = K.mul q q := by
  rw [al4 K a b c d, hac, hbd]

end

end FrobFunEq2

#print axioms FrobFunEq2.al3
#print axioms FrobFunEq2.al4
#print axioms FrobFunEq2.z3
#print axioms FrobFunEq2.fe_e3
#print axioms FrobFunEq2.fe_e4
