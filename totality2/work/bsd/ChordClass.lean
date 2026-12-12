/-
  bsd/ChordClass.lean — T39 (goal G289e-6a): the chord through two points with distinct x-coordinates, without
  assuming the third intersection point is distinct from them.
  Lean 4 core plus bsd/DescentHomFull (f, c2, c1, c0, cubic_eq) and lib/Vieta3 (cubic, cubic_diff, cancel_left).
  On y² = f(x) = (x − e₁)(x − e₂)(x − e₃) over an integral domain, let P₁, P₂ lie on the line y = λx + ν with
  x₁ ≠ x₂, and put
      x₃ := e₁ + e₂ + e₃ + λ² − x₁ − x₂,    y₃ := λx₃ + ν.
    factor2       the line cubic is (t − x₁)(t − x₂)(t − x₃) for every t           (two roots suffice)
    third_on      y₃² = f(x₃)                                                       (P₃ is on the curve)
    chord_sq      (x₁ − e)(x₂ − e)(x₃ − e) = (λe + ν)² for each root e = eᵢ          (descent image is multiplicative)
  This is DescentHomFull.collinear_sq without the hypotheses x₃ ≠ x₁, x₃ ≠ x₂: the third point is produced, not
  assumed (used to translate a descent class by a known point, G289e-6).
-/
import bsd.DescentHomFull

namespace ChordClass
open DetChain LibRing LibVieta DescentHomFull

variable {R : Type} (K : CRing R)

/-- Third root of the monic cubic through two roots. -/
def third (c2 x1 x2 : R) : R := sub K (K.neg c2) (K.add x1 x2)

/-- Linear remainder identity: cubic(t) = (t − x₁)(t − x₂)(t − x₃) + g₁₂·(t − x₁) + cubic(x₁). -/
theorem rem_identity (c2 c1 c0 x1 x2 t : R) :
    cubic K c2 c1 c0 t
      = K.add (K.add (K.mul (K.mul (sub K t x1) (sub K t x2)) (sub K t (third K c2 x1 x2)))
          (K.mul (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul c2 (K.add x1 x2))) c1)
            (sub K t x1)))
          (cubic K c2 c1 c0 x1) := by
  unfold cubic third; lib_ring

/-- **Two distinct roots determine the factorization.** -/
theorem factor2 (hK : NoZD K) (c2 c1 c0 x1 x2 : R) (h12 : x1 ≠ x2)
    (f1 : cubic K c2 c1 c0 x1 = K.zero) (f2 : cubic K c2 c1 c0 x2 = K.zero) (t : R) :
    cubic K c2 c1 c0 t = K.mul (K.mul (sub K t x1) (sub K t x2)) (sub K t (third K c2 x1 x2)) := by
  have zz : sub K K.zero K.zero = K.zero := by lib_ring
  have g12 := cancel_left K hK _ _ (sub_ne_zero K _ _ h12)
    (((cubic_diff K c2 c1 c0 x1 x2).symm.trans (by rw [f1, f2])).trans zz)
  rw [rem_identity K c2 c1 c0 x1 x2 t, g12, f1, zero_mul' K]
  lib_ring

theorem root_line (e1 e2 e3 l n x y : R) (hl : y = K.add (K.mul l x) n) (hc : K.mul y y = f K e1 e2 e3 x) :
    cubic K (c2 K e1 e2 e3 l) (c1 K e1 e2 e3 l n) (c0 K e1 e2 e3 n) x = K.zero := by
  rw [cubic_eq, ← hl, ← hc]; lib_ring

/-- **The third point is on the curve.** -/
theorem third_on (hK : NoZD K) (e1 e2 e3 l n x1 x2 y1 y2 : R) (h12 : x1 ≠ x2)
    (l1 : y1 = K.add (K.mul l x1) n) (l2 : y2 = K.add (K.mul l x2) n)
    (o1 : K.mul y1 y1 = f K e1 e2 e3 x1) (o2 : K.mul y2 y2 = f K e1 e2 e3 x2) :
    K.mul (K.add (K.mul l (third K (c2 K e1 e2 e3 l) x1 x2)) n) (K.add (K.mul l (third K (c2 K e1 e2 e3 l) x1 x2)) n)
      = f K e1 e2 e3 (third K (c2 K e1 e2 e3 l) x1 x2) := by
  have fac := factor2 K hK _ _ _ x1 x2 h12 (root_line K e1 e2 e3 l n x1 y1 l1 o1)
    (root_line K e1 e2 e3 l n x2 y2 l2 o2) (third K (c2 K e1 e2 e3 l) x1 x2)
  rw [cubic_eq] at fac
  have z3 : sub K (third K (c2 K e1 e2 e3 l) x1 x2) (third K (c2 K e1 e2 e3 l) x1 x2) = K.zero := by lib_ring
  rw [z3, mul_zero K] at fac
  exact (sub_zero_eq K _ _ fac).symm

/-- **Chord: product of the three descent coordinates is a square, at every root.** -/
theorem chord_sq (hK : NoZD K) (e1 e2 e3 l n x1 x2 y1 y2 : R) (h12 : x1 ≠ x2)
    (l1 : y1 = K.add (K.mul l x1) n) (l2 : y2 = K.add (K.mul l x2) n)
    (o1 : K.mul y1 y1 = f K e1 e2 e3 x1) (o2 : K.mul y2 y2 = f K e1 e2 e3 x2)
    (e : R) (he : e = e1 ∨ e = e2 ∨ e = e3) :
    K.mul (K.mul (sub K x1 e) (sub K x2 e)) (sub K (third K (c2 K e1 e2 e3 l) x1 x2) e)
      = K.mul (K.add (K.mul l e) n) (K.add (K.mul l e) n) := by
  have fac := factor2 K hK _ _ _ x1 x2 h12 (root_line K e1 e2 e3 l n x1 y1 l1 o1)
    (root_line K e1 e2 e3 l n x2 y2 l2 o2) e
  rw [cubic_eq] at fac
  have f0 : f K e1 e2 e3 e = K.zero := by
    rcases he with h | h | h <;> (rw [h]; unfold f; lib_ring)
  rw [f0] at fac
  have g : K.mul (K.mul (sub K x1 e) (sub K x2 e)) (sub K (third K (c2 K e1 e2 e3 l) x1 x2) e)
      = K.neg (K.mul (K.mul (sub K e x1) (sub K e x2)) (sub K e (third K (c2 K e1 e2 e3 l) x1 x2))) := by lib_ring
  rw [g, ← fac]; lib_ring

end ChordClass

#print axioms ChordClass.rem_identity
#print axioms ChordClass.factor2
#print axioms ChordClass.root_line
#print axioms ChordClass.third_on
#print axioms ChordClass.chord_sq
