/-
  bsd/TransQ.lean — T39 (goal G289e-6b): the chord step over Q on E_n : y² = x(x − n)(x + n), n = 42486.
  For two rational points P₁, P₂ with x₁ ≠ x₂, the slope λ = (y₂ − y₁)(x₂ − x₁)⁻¹ and ν = y₁ − λx₁ give the third point
  P₃ = (x₃, λx₃ + ν) on the curve, and for each root e ∈ {0, n, −n}
      (x₁ − e)(x₂ − e)(x₃ − e) = (λe + ν)².
    slope_line     λ(x₂ − x₁) = y₂ − y₁  ⇒  y₂ = λx₂ + ν
    chord_Q        the statement above (ChordClass.third_on, chord_sq with lib/RatField)
  Lean 4 core plus bsd/ChordClass, bsd/QModel, lib/RatField.
-/
import bsd.ChordClass
import bsd.QModel
import lib.RatField

namespace TransQ
open DetChain LibRing LibRat QModel

/-- slope through two points -/
def slope (x1 y1 x2 y2 : Q) : Q := ratR.mul (sub ratR y2 y1) (invQ (sub ratR x2 x1))

def icpt (x1 y1 x2 y2 : Q) : Q := sub ratR y1 (ratR.mul (slope x1 y1 x2 y2) x1)

theorem line1 (x1 y1 x2 y2 : Q) : y1 = ratR.add (ratR.mul (slope x1 y1 x2 y2) x1) (icpt x1 y1 x2 y2) := by
  unfold icpt; lib_ring

theorem line2 (x1 y1 x2 y2 : Q) (h12 : x1 ≠ x2) :
    y2 = ratR.add (ratR.mul (slope x1 y1 x2 y2) x2) (icpt x1 y1 x2 y2) := by
  have hne : sub ratR x2 x1 ≠ ratR.zero := LibVieta.sub_ne_zero ratR x2 x1 (fun h => h12 h.symm)
  have hinv : ratR.mul (sub ratR x2 x1) (invQ (sub ratR x2 x1)) = ratR.one := mul_invQ _ hne
  unfold icpt slope
  have e : ratR.add (ratR.mul (ratR.mul (sub ratR y2 y1) (invQ (sub ratR x2 x1))) x2)
        (sub ratR y1 (ratR.mul (ratR.mul (sub ratR y2 y1) (invQ (sub ratR x2 x1))) x1))
      = ratR.add y1 (ratR.mul (sub ratR y2 y1) (ratR.mul (sub ratR x2 x1) (invQ (sub ratR x2 x1)))) := by lib_ring
  rw [e, hinv]; lib_ring

/-- the third x-coordinate -/
def x3 (x1 y1 x2 y2 : Q) : Q :=
  ChordClass.third ratR (DescentHomFull.c2 ratR zeroQ nQ (negQ nQ) (slope x1 y1 x2 y2)) x1 x2

def y3 (x1 y1 x2 y2 : Q) : Q :=
  ratR.add (ratR.mul (slope x1 y1 x2 y2) (x3 x1 y1 x2 y2)) (icpt x1 y1 x2 y2)

/-- **The third point is on the curve.** -/
theorem third_onE (x1 y1 x2 y2 : Q) (h12 : x1 ≠ x2) (o1 : OnE x1 y1) (o2 : OnE x2 y2) :
    OnE (x3 x1 y1 x2 y2) (y3 x1 y1 x2 y2) :=
  ChordClass.third_on ratR rat_noZD zeroQ nQ (negQ nQ) _ _ x1 x2 y1 y2 h12
    (line1 x1 y1 x2 y2) (line2 x1 y1 x2 y2 h12) o1 o2

/-- **Chord: product of the three descent coordinates is a square.** -/
theorem chord_Q (x1 y1 x2 y2 : Q) (h12 : x1 ≠ x2) (o1 : OnE x1 y1) (o2 : OnE x2 y2) (e : Q)
    (he : e = zeroQ ∨ e = nQ ∨ e = negQ nQ) :
    ratR.mul (ratR.mul (sub ratR x1 e) (sub ratR x2 e)) (sub ratR (x3 x1 y1 x2 y2) e)
      = ratR.mul (ratR.add (ratR.mul (slope x1 y1 x2 y2) e) (icpt x1 y1 x2 y2))
          (ratR.add (ratR.mul (slope x1 y1 x2 y2) e) (icpt x1 y1 x2 y2)) :=
  ChordClass.chord_sq ratR rat_noZD zeroQ nQ (negQ nQ) _ _ x1 x2 y1 y2 h12
    (line1 x1 y1 x2 y2) (line2 x1 y1 x2 y2 h12) o1 o2 e he

end TransQ

#print axioms TransQ.line1
#print axioms TransQ.line2
#print axioms TransQ.third_onE
#print axioms TransQ.chord_Q
