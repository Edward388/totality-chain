/-
  bsd/ChordTor.lean — T39 (goal G289e-7b3, case 3b): the chord through a point T = (e₁, 0) of E[2] and P₂ = (x₂, y₂)
  meets the curve again at the abscissa of the translate (bsd/TorTrans): with v = (x₂ − e₁)⁻¹, slope l = y₂v,
      third root = s₁ + l² − e₁ − x₂ = e₁ + (e₁ − a)(e₁ − b)·v = TorTrans.xT.
  Proof: l² = f(x₂)v², and the difference of both sides is ((x₂ − e₁)v − 1)·Z for an explicit Z.
    chord_tor1, chord_tor2, chord_tor3    e₁ in the first, second, third root position (any commutative ring)
    x3_T0, x3_T1, x3_T2                    E_42486 over ℚ: TransQ.x3 through (0,0), (n,0), (−n,0)
  Lean 4 core plus bsd/TransQ, bsd/TorTrans.
-/
import bsd.TransQ
import bsd.TorTrans

namespace ChordTor
open DetChain LibRing

section gen
variable {R : Type} (K : CRing R)

/-- the cofactor Z -/
def Z (e1 a b x2 v : R) : R :=
  K.add (K.mul (K.add (sub K x2 e1) (K.add (K.add e1 e1) (K.neg (K.add a b)))) (K.add (K.mul (sub K x2 e1) v) K.one))
    (K.mul (TorTrans.A K e1 a b) v)

theorem chord_tor1 (e1 a b x2 y2 v : R) (hy : K.mul y2 y2 = DescentHomFull.f K e1 a b x2)
    (hv : K.mul (sub K x2 e1) v = K.one) :
    ChordClass.third K (DescentHomFull.c2 K e1 a b (K.mul (sub K y2 K.zero) v)) e1 x2 = TorTrans.xT K e1 a b v := by
  calc ChordClass.third K (DescentHomFull.c2 K e1 a b (K.mul (sub K y2 K.zero) v)) e1 x2
      = K.add (K.add (K.add a b) (K.neg x2)) (K.mul (K.mul y2 y2) (K.mul v v)) := by
        unfold ChordClass.third DescentHomFull.c2 LibRing.sub; lib_ring
    _ = K.add (K.add (K.add a b) (K.neg x2)) (K.mul (DescentHomFull.f K e1 a b x2) (K.mul v v)) := by rw [hy]
    _ = K.add (TorTrans.xT K e1 a b v) (K.mul (K.add (K.mul (sub K x2 e1) v) (K.neg K.one)) (Z K e1 a b x2 v)) := by
        unfold Z DescentHomFull.f TorTrans.xT TorTrans.A LibRing.sub; lib_ring
    _ = TorTrans.xT K e1 a b v := by rw [hv]; lib_ring

theorem chord_tor2 (a e1 b x2 y2 v : R) (hy : K.mul y2 y2 = DescentHomFull.f K a e1 b x2)
    (hv : K.mul (sub K x2 e1) v = K.one) :
    ChordClass.third K (DescentHomFull.c2 K a e1 b (K.mul (sub K y2 K.zero) v)) e1 x2 = TorTrans.xT K e1 a b v := by
  calc ChordClass.third K (DescentHomFull.c2 K a e1 b (K.mul (sub K y2 K.zero) v)) e1 x2
      = K.add (K.add (K.add a b) (K.neg x2)) (K.mul (K.mul y2 y2) (K.mul v v)) := by
        unfold ChordClass.third DescentHomFull.c2 LibRing.sub; lib_ring
    _ = K.add (K.add (K.add a b) (K.neg x2)) (K.mul (DescentHomFull.f K a e1 b x2) (K.mul v v)) := by rw [hy]
    _ = K.add (TorTrans.xT K e1 a b v) (K.mul (K.add (K.mul (sub K x2 e1) v) (K.neg K.one)) (Z K e1 a b x2 v)) := by
        unfold Z DescentHomFull.f TorTrans.xT TorTrans.A LibRing.sub; lib_ring
    _ = TorTrans.xT K e1 a b v := by rw [hv]; lib_ring

theorem chord_tor3 (a b e1 x2 y2 v : R) (hy : K.mul y2 y2 = DescentHomFull.f K a b e1 x2)
    (hv : K.mul (sub K x2 e1) v = K.one) :
    ChordClass.third K (DescentHomFull.c2 K a b e1 (K.mul (sub K y2 K.zero) v)) e1 x2 = TorTrans.xT K e1 a b v := by
  calc ChordClass.third K (DescentHomFull.c2 K a b e1 (K.mul (sub K y2 K.zero) v)) e1 x2
      = K.add (K.add (K.add a b) (K.neg x2)) (K.mul (K.mul y2 y2) (K.mul v v)) := by
        unfold ChordClass.third DescentHomFull.c2 LibRing.sub; lib_ring
    _ = K.add (K.add (K.add a b) (K.neg x2)) (K.mul (DescentHomFull.f K a b e1 x2) (K.mul v v)) := by rw [hy]
    _ = K.add (TorTrans.xT K e1 a b v) (K.mul (K.add (K.mul (sub K x2 e1) v) (K.neg K.one)) (Z K e1 a b x2 v)) := by
        unfold Z DescentHomFull.f TorTrans.xT TorTrans.A LibRing.sub; lib_ring
    _ = TorTrans.xT K e1 a b v := by rw [hv]; lib_ring

end gen

open LibRat QModel

theorem x3_T0 (x2 y2 : Q) (o : OnE x2 y2) (h : sub ratR x2 zeroQ ≠ zeroQ) :
    TransQ.x3 zeroQ zeroQ x2 y2 = TorTrans.xT ratR zeroQ nQ (negQ nQ) (invQ (sub ratR x2 zeroQ)) :=
  chord_tor1 ratR zeroQ nQ (negQ nQ) x2 y2 _ o (mul_invQ _ h)

theorem x3_T1 (x2 y2 : Q) (o : OnE x2 y2) (h : sub ratR x2 nQ ≠ zeroQ) :
    TransQ.x3 nQ zeroQ x2 y2 = TorTrans.xT ratR nQ zeroQ (negQ nQ) (invQ (sub ratR x2 nQ)) :=
  chord_tor2 ratR zeroQ nQ (negQ nQ) x2 y2 _ o (mul_invQ _ h)

theorem x3_T2 (x2 y2 : Q) (o : OnE x2 y2) (h : sub ratR x2 (negQ nQ) ≠ zeroQ) :
    TransQ.x3 (negQ nQ) zeroQ x2 y2 = TorTrans.xT ratR (negQ nQ) zeroQ nQ (invQ (sub ratR x2 (negQ nQ))) :=
  chord_tor3 ratR zeroQ nQ (negQ nQ) x2 y2 _ o (mul_invQ _ h)

end ChordTor

#print axioms ChordTor.chord_tor1
#print axioms ChordTor.chord_tor2
#print axioms ChordTor.chord_tor3
#print axioms ChordTor.x3_T0
#print axioms ChordTor.x3_T1
#print axioms ChordTor.x3_T2
