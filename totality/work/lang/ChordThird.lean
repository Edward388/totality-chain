/-
  lang/ChordThird — LGL Shimura step, piece E10 (the chord construction of the group law on a Weierstrass curve).
  Let g(x) = x^3 + p x^2 + q x + r (for y^2 = x^3 + a_2 x^2 + a_4 x + a_6 cut by the line y = m x + c:
  p = a_2 − m^2, q = a_4 − 2 m c, r = a_6 − c^2). If x_1, x_2 are roots of g with x_1 − x_2 a unit, the third
  intersection x_3 = −p − x_1 − x_2 is a root as well:
      g(x) = (x − x_1)(x − x_2)(x − x_3) + α x + β                               (split)
      g(x_1) = g(x_2) = 0, d (x_1 − x_2) = 1  ⇒  α = 0, β = 0, g(x_3) = 0        (alpha_zero, beta_zero, third_root)
  the algebraic core of P + Q = −(third point), constructed without choosing roots.
    gc, x3, alpha, beta, split, lin_root, alpha_zero, beta_zero, third_root
  Lean 4 core plus lang/FrobTrace2 (for lib_ring); proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace ChordThird

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- g(x) = x^3 + p x^2 + q x + r. -/
def gc (p q r x : R) : R := K.add (K.add (K.add (K.mul x (K.mul x x)) (K.mul p (K.mul x x))) (K.mul q x)) r

/-- x_3 = −p − x_1 − x_2. -/
def x3 (p x1 x2 : R) : R := K.add (K.add (K.neg p) (K.neg x1)) (K.neg x2)

/-- α = q − (x_1 x_2 + x_1 x_3 + x_2 x_3). -/
def alpha (p q x1 x2 : R) : R :=
  K.add q (K.neg (K.add (K.add (K.mul x1 x2) (K.mul x1 (x3 K p x1 x2))) (K.mul x2 (x3 K p x1 x2))))

/-- β = r + x_1 x_2 x_3. -/
def beta (p r x1 x2 : R) : R := K.add r (K.mul (K.mul x1 x2) (x3 K p x1 x2))

theorem split (p q r x1 x2 x : R) :
    gc K p q r x = K.add (K.add (K.mul (K.mul (K.add x (K.neg x1)) (K.add x (K.neg x2))) (K.add x (K.neg (x3 K p x1 x2))))
      (K.mul (alpha K p q x1 x2) x)) (beta K p r x1 x2) := by
  unfold gc alpha beta x3
  lib_ring

/-- a root x_i of g gives α x_i + β = 0. -/
theorem lin_root (p q r x1 x2 x : R) (hx : gc K p q r x = K.zero)
    (hp : K.mul (K.mul (K.add x (K.neg x1)) (K.add x (K.neg x2))) (K.add x (K.neg (x3 K p x1 x2))) = K.zero) :
    K.add (K.mul (alpha K p q x1 x2) x) (beta K p r x1 x2) = K.zero := by
  have s := split K p q r x1 x2 x
  rw [hx, hp] at s
  refine Eq.trans ?_ s.symm
  lib_ring

theorem alpha_zero (p q r x1 x2 d : R) (h1 : gc K p q r x1 = K.zero) (h2 : gc K p q r x2 = K.zero)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) : alpha K p q x1 x2 = K.zero := by
  have t1 := lin_root K p q r x1 x2 x1 h1 (by lib_ring)
  have t2 := lin_root K p q r x1 x2 x2 h2 (by lib_ring)
  have e1 : alpha K p q x1 x2 = K.mul (K.mul d (K.add x1 (K.neg x2))) (alpha K p q x1 x2) := by
    rw [hd]
    lib_ring
  have e2 : K.mul (K.mul d (K.add x1 (K.neg x2))) (alpha K p q x1 x2)
      = K.mul d (K.add (K.add (K.mul (alpha K p q x1 x2) x1) (beta K p r x1 x2))
          (K.neg (K.add (K.mul (alpha K p q x1 x2) x2) (beta K p r x1 x2)))) := by lib_ring
  rw [e1, e2, t1, t2]
  lib_ring

theorem beta_zero (p q r x1 x2 d : R) (h1 : gc K p q r x1 = K.zero) (h2 : gc K p q r x2 = K.zero)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) : beta K p r x1 x2 = K.zero := by
  have t1 := lin_root K p q r x1 x2 x1 h1 (by lib_ring)
  have e : beta K p r x1 x2
      = K.add (K.add (K.mul (alpha K p q x1 x2) x1) (beta K p r x1 x2)) (K.neg (K.mul (alpha K p q x1 x2) x1)) := by
    lib_ring
  rw [e, t1, alpha_zero K p q r x1 x2 d h1 h2 hd]
  lib_ring

/-- **the third intersection of the chord is on the curve.** -/
theorem third_root (p q r x1 x2 d : R) (h1 : gc K p q r x1 = K.zero) (h2 : gc K p q r x2 = K.zero)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) : gc K p q r (x3 K p x1 x2) = K.zero := by
  rw [split K p q r x1 x2 (x3 K p x1 x2), alpha_zero K p q r x1 x2 d h1 h2 hd, beta_zero K p q r x1 x2 d h1 h2 hd]
  lib_ring

end

end ChordThird

#print axioms ChordThird.gc
#print axioms ChordThird.x3
#print axioms ChordThird.alpha
#print axioms ChordThird.beta
#print axioms ChordThird.split
#print axioms ChordThird.lin_root
#print axioms ChordThird.alpha_zero
#print axioms ChordThird.beta_zero
#print axioms ChordThird.third_root
