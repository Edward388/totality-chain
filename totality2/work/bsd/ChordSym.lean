/-
  bsd/ChordSym.lean — T39 (goal G289e-7b3): chord facts needed for the torsion cases of the class additivity.
    on_root1/2/3    a point of y² = f(x) with x a root has y = 0       (no zero divisors)
    tor_y           a point of E_42486 with x ∈ {0, n, −n} has y = 0
    slope_symm      (y₂ − y₁)/(x₂ − x₁) = (y₁ − y₂)/(x₁ − x₂)           (inverses on both sides)
    third_symm      the third root does not depend on the order
    x3_symm         TransQ.x3 x₁ y₁ x₂ y₂ = TransQ.x3 x₂ y₂ x₁ y₁ for x₁ ≠ x₂
    third_tor       the chord through two points of E[2] (slope 0) meets the third one
  Lean 4 core plus bsd/StepFull.
-/
import bsd.StepFull

namespace ChordSym
open DetChain LibRing

section gen
variable {R : Type} (K : CRing R)

theorem sq_zero (hK : NoZD K) (y : R) (h : K.mul y y = K.zero) : y = K.zero :=
  (hK y y h).elim id id

theorem on_root1 (hK : NoZD K) (e1 e2 e3 y : R) (o : K.mul y y = DescentHomFull.f K e1 e2 e3 e1) : y = K.zero :=
  sq_zero K hK y (o.trans (by unfold DescentHomFull.f LibRing.sub; lib_ring))

theorem on_root2 (hK : NoZD K) (e1 e2 e3 y : R) (o : K.mul y y = DescentHomFull.f K e1 e2 e3 e2) : y = K.zero :=
  sq_zero K hK y (o.trans (by unfold DescentHomFull.f LibRing.sub; lib_ring))

theorem on_root3 (hK : NoZD K) (e1 e2 e3 y : R) (o : K.mul y y = DescentHomFull.f K e1 e2 e3 e3) : y = K.zero :=
  sq_zero K hK y (o.trans (by unfold DescentHomFull.f LibRing.sub; lib_ring))

theorem slope_symm (x1 y1 x2 y2 i j : R) (hi : K.mul (sub K x2 x1) i = K.one) (hj : K.mul (sub K x1 x2) j = K.one) :
    K.mul (sub K y2 y1) i = K.mul (sub K y1 y2) j := by
  calc K.mul (sub K y2 y1) i = K.mul (sub K y2 y1) (K.mul i (K.mul (sub K x1 x2) j)) := by rw [hj]; lib_ring
    _ = K.mul (sub K y1 y2) (K.mul (K.mul (sub K x2 x1) i) j) := by unfold LibRing.sub; lib_ring
    _ = K.mul (sub K y1 y2) j := by rw [hi]; lib_ring

theorem third_symm (c2 x1 x2 : R) : ChordClass.third K c2 x1 x2 = ChordClass.third K c2 x2 x1 := by
  unfold ChordClass.third LibRing.sub; lib_ring

theorem third_tor (a b c x1 x2 x3 z v : R) (hs : K.add (K.add x1 x2) x3 = K.add (K.add a b) c) :
    ChordClass.third K (DescentHomFull.c2 K a b c (K.mul (sub K z z) v)) x1 x2 = x3 := by
  calc ChordClass.third K (DescentHomFull.c2 K a b c (K.mul (sub K z z) v)) x1 x2
      = K.add (K.add (K.add a b) c) (K.neg (K.add x1 x2)) := by
        unfold ChordClass.third DescentHomFull.c2 LibRing.sub; lib_ring
    _ = K.add (K.add (K.add x1 x2) x3) (K.neg (K.add x1 x2)) := by rw [hs]
    _ = x3 := by lib_ring

end gen

open LibRat QModel StepFull

theorem tor_y (x y : Q) (o : OnE x y) (β1 β2 : B5S.B5) (t : TorCls x β1 β2) : y = zeroQ := by
  rcases t with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩
  · subst e; exact on_root1 ratR rat_noZD zeroQ nQ (negQ nQ) y o
  · subst e; exact on_root2 ratR rat_noZD zeroQ nQ (negQ nQ) y o
  · subst e; exact on_root3 ratR rat_noZD zeroQ nQ (negQ nQ) y o

theorem sub_ne_of_ne (a b : Q) (h : a ≠ b) : sub ratR a b ≠ zeroQ := fun e => h (LibVieta.sub_zero_eq ratR a b e)

theorem x3_symm (x1 y1 x2 y2 : Q) (h : x1 ≠ x2) : TransQ.x3 x1 y1 x2 y2 = TransQ.x3 x2 y2 x1 y1 := by
  unfold TransQ.x3 TransQ.slope
  rw [slope_symm ratR x1 y1 x2 y2 _ _ (mul_invQ _ (sub_ne_of_ne x2 x1 (fun e => h e.symm)))
    (mul_invQ _ (sub_ne_of_ne x1 x2 h))]
  exact third_symm ratR _ x1 x2

end ChordSym

#print axioms ChordSym.sq_zero
#print axioms ChordSym.on_root1
#print axioms ChordSym.on_root2
#print axioms ChordSym.on_root3
#print axioms ChordSym.slope_symm
#print axioms ChordSym.third_symm
#print axioms ChordSym.third_tor
#print axioms ChordSym.tor_y
#print axioms ChordSym.sub_ne_of_ne
#print axioms ChordSym.x3_symm
