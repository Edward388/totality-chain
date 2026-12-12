/-
  bsd/PtAdd.lean — T39 (goal G289e-7b2): rational points of E_42486 : y² = x(x − n)(x + n) with the point O, and the
  chord–tangent addition as a function (case splits by the Boolean test bsd/QDec.qbeq):
      O + P = P,   P + O = P,
      x₁ ≠ x₂:            P₁ + P₂ = (x₃, −y₃)          (third point of the chord, bsd/TransQ)
      x₁ = x₂, y₁ = −y₂:  P₁ + P₂ = O
      x₁ = x₂, y₁ ≠ −y₂:  P₁ + P₂ = 2P₁ = (x₂(P₁), y₂(P₁))   (bsd/DoublingGen, bsd/DblOn)
    on_add     the sum of two points on E is on E
    on_neg     −P is on E
  Lean 4 core plus bsd/TransQ, bsd/DblOn, bsd/QDec.
-/
import bsd.TransQ
import bsd.DblOn
import bsd.QDec
import bsd.Kernel2

namespace PtAdd
open DetChain LibRing LibRat QModel QDec

inductive Pt where
  | O : Pt
  | A : Q → Q → Pt

def OnPt : Pt → Prop
  | Pt.O => True
  | Pt.A x y => OnE x y

def dblX (x y : Q) : Q := DoublingGen.x2 ratR zeroQ nQ (negQ nQ) x (invQ (TrianglePoint.two ratR y))
def dblY (x y : Q) : Q := DblOn.yD ratR zeroQ nQ (negQ nQ) x y (invQ (TrianglePoint.two ratR y))

def neg : Pt → Pt
  | Pt.O => Pt.O
  | Pt.A x y => Pt.A x (ratR.neg y)

/-- the sum of two affine points -/
def addA (x1 y1 x2 y2 : Q) : Pt :=
  match qbeq x1 x2 with
  | false => Pt.A (TransQ.x3 x1 y1 x2 y2) (ratR.neg (TransQ.y3 x1 y1 x2 y2))
  | true =>
    match qbeq y1 (ratR.neg y2) with
    | true => Pt.O
    | false => Pt.A (dblX x1 y1) (dblY x1 y1)

def add : Pt → Pt → Pt
  | Pt.O, P => P
  | Pt.A x y, Pt.O => Pt.A x y
  | Pt.A x1 y1, Pt.A x2 y2 => addA x1 y1 x2 y2

theorem neg_onE (x y : Q) (o : OnE x y) : OnE x (ratR.neg y) :=
  (show ratR.mul (ratR.neg y) (ratR.neg y) = ratR.mul y y by lib_ring).trans o

theorem on_neg : ∀ P : Pt, OnPt P → OnPt (neg P)
  | Pt.O, _ => trivial
  | Pt.A x y, h => neg_onE x y h

/-- the doubling branch: x₁ = x₂ and y₁ ≠ −y₂ force y₁ = y₂ and 2y₁ ≠ 0 -/
theorem dbl_w (x y1 y2 : Q) (o1 : OnE x y1) (o2 : OnE x y2) (hne : y1 ≠ ratR.neg y2) :
    ratR.mul (TrianglePoint.two ratR y1) (invQ (TrianglePoint.two ratR y1)) = ratR.one := by
  have e : ratR.mul y1 y1 = ratR.mul y2 y2 := o1.trans o2.symm
  cases DblOn.sq_cases ratR rat_noZD y1 y2 e with
  | inl h => exact mul_invQ _ (DblOn.two_ne_of ratR rat_noZD Kernel2.two_one_ne y1 y2 h hne)
  | inr h => exact absurd h hne

theorem on_addA (x1 y1 x2 y2 : Q) (hP : OnE x1 y1) (hQ : OnE x2 y2) : OnPt (addA x1 y1 x2 y2) := by
    unfold addA
    cases h : qbeq x1 x2 with
    | false => exact neg_onE _ _ (TransQ.third_onE x1 y1 x2 y2 (qbeq_false _ _ h) hP hQ)
    | true =>
      have hx := qbeq_true _ _ h
      cases hx
      cases h2 : qbeq y1 (ratR.neg y2) with
      | true => exact trivial
      | false =>
        exact DblOn.dbl_on ratR zeroQ nQ (negQ nQ) x1 y1 _ hP (dbl_w x1 y1 y2 hP hQ (qbeq_false _ _ h2))

theorem on_add : ∀ P1 P2 : Pt, OnPt P1 → OnPt P2 → OnPt (add P1 P2)
  | Pt.O, _, _, h2 => h2
  | Pt.A _ _, Pt.O, h1, _ => h1
  | Pt.A x1 y1, Pt.A x2 y2, h1, h2 => on_addA x1 y1 x2 y2 h1 h2

end PtAdd

#print axioms PtAdd.neg_onE
#print axioms PtAdd.on_neg
#print axioms PtAdd.dbl_w
#print axioms PtAdd.on_addA
#print axioms PtAdd.on_add
