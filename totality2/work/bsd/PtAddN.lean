/-
  bsd/PtAddN.lean — T39 (goal G289f-4a): the chord–tangent addition on E_n : y² = x(x − n)(x + n) with n a rational
  parameter (bsd/PtAdd fixes n = 42486).  Same point type bsd/PtAdd.Pt; the chord step uses bsd/TransQ.slope, icpt.
    x3n, y3n            third point of the chord
    third_onEn          the third point is on E_n
    chord_Qn            (x₁ − e)(x₂ − e)(x₃ − e) = (λe + ν)² for e ∈ {0, n, −n}
    addN, on_addN       the sum of two points on E_n is on E_n
    addN_42486          at n = 42486 the sum is bsd/PtAdd.add
  Lean 4 core plus bsd/PtAdd, bsd/QModelN.
-/
import bsd.PtAdd
import bsd.QModelN

namespace PtAddN
open DetChain LibRing LibRat QModel QDec PtAdd QModelN

def OnPtN (n : Q) : Pt → Prop
  | Pt.O => True
  | Pt.A x y => OnEn n x y

def x3n (n x1 y1 x2 y2 : Q) : Q :=
  ChordClass.third ratR (DescentHomFull.c2 ratR zeroQ n (negQ n) (TransQ.slope x1 y1 x2 y2)) x1 x2

def y3n (n x1 y1 x2 y2 : Q) : Q :=
  ratR.add (ratR.mul (TransQ.slope x1 y1 x2 y2) (x3n n x1 y1 x2 y2)) (TransQ.icpt x1 y1 x2 y2)

theorem third_onEn (n x1 y1 x2 y2 : Q) (h12 : x1 ≠ x2) (o1 : OnEn n x1 y1) (o2 : OnEn n x2 y2) :
    OnEn n (x3n n x1 y1 x2 y2) (y3n n x1 y1 x2 y2) :=
  ChordClass.third_on ratR rat_noZD zeroQ n (negQ n) _ _ x1 x2 y1 y2 h12
    (TransQ.line1 x1 y1 x2 y2) (TransQ.line2 x1 y1 x2 y2 h12) o1 o2

theorem chord_Qn (n x1 y1 x2 y2 : Q) (h12 : x1 ≠ x2) (o1 : OnEn n x1 y1) (o2 : OnEn n x2 y2) (e : Q)
    (he : e = zeroQ ∨ e = n ∨ e = negQ n) :
    ratR.mul (ratR.mul (sub ratR x1 e) (sub ratR x2 e)) (sub ratR (x3n n x1 y1 x2 y2) e)
      = ratR.mul (ratR.add (ratR.mul (TransQ.slope x1 y1 x2 y2) e) (TransQ.icpt x1 y1 x2 y2))
          (ratR.add (ratR.mul (TransQ.slope x1 y1 x2 y2) e) (TransQ.icpt x1 y1 x2 y2)) :=
  ChordClass.chord_sq ratR rat_noZD zeroQ n (negQ n) _ _ x1 x2 y1 y2 h12
    (TransQ.line1 x1 y1 x2 y2) (TransQ.line2 x1 y1 x2 y2 h12) o1 o2 e he

def dblXn (n x y : Q) : Q := DoublingGen.x2 ratR zeroQ n (negQ n) x (invQ (TrianglePoint.two ratR y))
def dblYn (n x y : Q) : Q := DblOn.yD ratR zeroQ n (negQ n) x y (invQ (TrianglePoint.two ratR y))

def addAN (n x1 y1 x2 y2 : Q) : Pt :=
  match qbeq x1 x2 with
  | false => Pt.A (x3n n x1 y1 x2 y2) (ratR.neg (y3n n x1 y1 x2 y2))
  | true =>
    match qbeq y1 (ratR.neg y2) with
    | true => Pt.O
    | false => Pt.A (dblXn n x1 y1) (dblYn n x1 y1)

def addN (n : Q) : Pt → Pt → Pt
  | Pt.O, P => P
  | Pt.A x y, Pt.O => Pt.A x y
  | Pt.A x1 y1, Pt.A x2 y2 => addAN n x1 y1 x2 y2

theorem neg_onEn (n x y : Q) (o : OnEn n x y) : OnEn n x (ratR.neg y) :=
  (show ratR.mul (ratR.neg y) (ratR.neg y) = ratR.mul y y by lib_ring).trans o

theorem dbl_wn (n x y1 y2 : Q) (o1 : OnEn n x y1) (o2 : OnEn n x y2) (hne : y1 ≠ ratR.neg y2) :
    ratR.mul (TrianglePoint.two ratR y1) (invQ (TrianglePoint.two ratR y1)) = ratR.one := by
  have e : ratR.mul y1 y1 = ratR.mul y2 y2 := o1.trans o2.symm
  cases DblOn.sq_cases ratR rat_noZD y1 y2 e with
  | inl h => exact mul_invQ _ (DblOn.two_ne_of ratR rat_noZD Kernel2.two_one_ne y1 y2 h hne)
  | inr h => exact absurd h hne

theorem on_addAN (n x1 y1 x2 y2 : Q) (hP : OnEn n x1 y1) (hQ : OnEn n x2 y2) :
    OnPtN n (addAN n x1 y1 x2 y2) := by
  unfold addAN
  cases h : qbeq x1 x2 with
  | false => exact neg_onEn n _ _ (third_onEn n x1 y1 x2 y2 (qbeq_false _ _ h) hP hQ)
  | true =>
    have hx := qbeq_true _ _ h
    cases hx
    cases h2 : qbeq y1 (ratR.neg y2) with
    | true => exact trivial
    | false =>
      exact DblOn.dbl_on ratR zeroQ n (negQ n) x1 y1 _ hP (dbl_wn n x1 y1 y2 hP hQ (qbeq_false _ _ h2))

theorem on_addN (n : Q) : ∀ P1 P2 : Pt, OnPtN n P1 → OnPtN n P2 → OnPtN n (addN n P1 P2)
  | Pt.O, _, _, h2 => h2
  | Pt.A _ _, Pt.O, h1, _ => h1
  | Pt.A x1 y1, Pt.A x2 y2, h1, h2 => on_addAN n x1 y1 x2 y2 h1 h2

theorem addN_42486 : ∀ P1 P2 : Pt, addN nQ P1 P2 = add P1 P2
  | Pt.O, _ => rfl
  | Pt.A _ _, Pt.O => rfl
  | Pt.A _ _, Pt.A _ _ => rfl

theorem onPtN_42486 : ∀ P : Pt, OnPtN nQ P ↔ OnPt P
  | Pt.O => Iff.rfl
  | Pt.A _ _ => Iff.rfl

end PtAddN

#print axioms PtAddN.third_onEn
#print axioms PtAddN.chord_Qn
#print axioms PtAddN.neg_onEn
#print axioms PtAddN.dbl_wn
#print axioms PtAddN.on_addAN
#print axioms PtAddN.on_addN
#print axioms PtAddN.addN_42486
#print axioms PtAddN.onPtN_42486
