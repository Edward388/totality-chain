/-
  lang/TangentThird — LGL Shimura step, piece E10 (the tangent construction: doubling a point). For
  g(x) = x^3 + p x^2 + q x + r (lang/ChordThird.gc) with derivative g'(x) = 3 x^2 + 2 p x + q (dg), a double root
  x_1 (g(x_1) = 0, g'(x_1) = 0) gives the third root x_3 = −p − 2 x_1:
      g(x) = (x − x_1)^2 (x − x_3) + α x + β,  α = g'(x_1)                            (split2, alpha2_eq)
      g(x_1) = 0, g'(x_1) = 0  ⇒  g(x_3) = 0                                          (tangent_root)
  no inverse needed: the doubling formula x(2P) = m^2 − a_2 − 2 x_1 with m = f'(x_1)/(2 y_1) then follows as in
  lang/ChordPoint.
    dg, x3t, alpha2, beta2, split2, alpha2_eq, tangent_root
  Lean 4 core plus lang/ChordThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordThird

namespace TangentThird

open DetChain LibRing ChordThird

section
variable {R : Type} (K : CRing R)

/-- g'(x) = 3 x^2 + 2 p x + q. -/
def dg (p q x : R) : R :=
  K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add K.one K.one) (K.mul p x))) q

/-- x_3 = −p − 2 x_1. -/
def x3t (p x1 : R) : R := K.add (K.neg p) (K.neg (K.add x1 x1))

/-- α = q − (x_1^2 + 2 x_1 x_3). -/
def alpha2 (p q x1 : R) : R := K.add q (K.neg (K.add (K.mul x1 x1) (K.mul (K.add x1 x1) (x3t K p x1))))

/-- β = r + x_1^2 x_3. -/
def beta2 (p r x1 : R) : R := K.add r (K.mul (K.mul x1 x1) (x3t K p x1))

theorem split2 (p q r x1 x : R) :
    gc K p q r x = K.add (K.add (K.mul (K.mul (K.add x (K.neg x1)) (K.add x (K.neg x1))) (K.add x (K.neg (x3t K p x1))))
      (K.mul (alpha2 K p q x1) x)) (beta2 K p r x1) := by
  unfold gc alpha2 beta2 x3t
  lib_ring

theorem alpha2_eq (p q x1 : R) : dg K p q x1 = alpha2 K p q x1 := by
  unfold dg alpha2 x3t
  lib_ring

/-- **a double root x_1 forces the root −p − 2 x_1.** -/
theorem tangent_root (p q r x1 : R) (h0 : gc K p q r x1 = K.zero) (h1 : dg K p q x1 = K.zero) :
    gc K p q r (x3t K p x1) = K.zero := by
  have ha : alpha2 K p q x1 = K.zero := (alpha2_eq K p q x1).symm.trans h1
  have s := split2 K p q r x1 x1
  rw [h0, ha] at s
  have hb : beta2 K p r x1 = K.zero := by
    have e : beta2 K p r x1 = K.add (K.add (K.mul (K.mul (K.add x1 (K.neg x1)) (K.add x1 (K.neg x1))) (K.add x1 (K.neg (x3t K p x1))))
        (K.mul K.zero x1)) (beta2 K p r x1) := by lib_ring
    rw [e, ← s]
  rw [split2 K p q r x1 (x3t K p x1), ha, hb]
  lib_ring

end

end TangentThird

#print axioms TangentThird.dg
#print axioms TangentThird.x3t
#print axioms TangentThird.alpha2
#print axioms TangentThird.beta2
#print axioms TangentThird.split2
#print axioms TangentThird.alpha2_eq
#print axioms TangentThird.tangent_root
