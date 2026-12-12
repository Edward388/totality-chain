/-
  lib/TwoTors.lean — T46 shared library, cycle 689 (G536–G538): closed form for adding the 2-torsion point (0, 0).

  Curve y² = x³ + u x² + v x (= x(x² + ux + v); LibChordA.onE K u v 0), T = (0, 0):
    tauT_on     wx = 1, (x, y) on the curve ⇒ τ_T(x, y) = (v w, −v y w²) on the curve
    tauT_inv    if also zv = 1 ⇒ τ_T(τ_T P) = P   (inverse coordinate of τ_T: 1/(vw) = z x)
    tauT_chord  τ_T P = the point of ChordInv.add_T (t = 0, λ = y w)
  Lean 4 core only, no axioms.
-/
import lib.ChordInv

namespace LibTwoTors
open DetChain LibRing LibChordA

variable {R : Type} (K : CRing R)

/-- **P + (0,0) = (v/x, −v y/x²).** -/
theorem tauT_on (u v x y w : R) (h : onE K u v K.zero x y) (hw : K.mul w x = K.one) :
    onE K u v K.zero (K.mul v w) (K.neg (K.mul (K.mul v y) (K.mul w w))) := by
  unfold onE at *
  lib_lc K [h, hw] [K.mul (K.mul v v) (K.mul (K.mul w w) (K.mul w w)),
    K.add (K.add (K.mul (K.mul (K.mul v v) w) (K.add (K.add (K.mul (K.mul w w) (K.mul x x)) (K.mul w x)) K.one))
      (K.mul (K.mul (K.mul u (K.mul v v)) (K.mul w w)) (K.add (K.mul w x) K.one)))
      (K.mul (K.mul (K.mul v v) v) (K.mul (K.mul w w) w))]

/-- **τ_T is an involution.** -/
theorem tauT_inv (v x y w z : R) (hw : K.mul w x = K.one) (hz : K.mul z v = K.one) :
    K.mul v (K.mul z x) = x ∧
    K.neg (K.mul (K.mul v (K.neg (K.mul (K.mul v y) (K.mul w w)))) (K.mul (K.mul z x) (K.mul z x))) = y := by
  refine ⟨?_, ?_⟩
  · have : K.mul v (K.mul z x) = K.mul (K.mul z v) x := by lib_ring
    rw [this, hz]; lib_ring
  · have : K.neg (K.mul (K.mul v (K.neg (K.mul (K.mul v y) (K.mul w w)))) (K.mul (K.mul z x) (K.mul z x)))
        = K.mul (K.mul (K.mul (K.mul z v) (K.mul z v)) (K.mul (K.mul w x) (K.mul w x))) y := by lib_ring
    rw [this, hz, hw]; lib_ring

/-- **Same point as ChordInv.add_T (t = 0).** -/
theorem tauT_chord (u v x y w : R) (h : onE K u v K.zero x y) (hw : K.mul w x = K.one) :
    sub K (sub K (sub K (K.mul (K.mul y w) (K.mul y w)) u) x) K.zero = K.mul v w ∧
    sub K (K.mul (K.mul y w) (sub K x (sub K (sub K (sub K (K.mul (K.mul y w) (K.mul y w)) u) x) K.zero))) y
      = K.neg (K.mul (K.mul v y) (K.mul w w)) := by
  unfold onE at h
  have hx3 : sub K (sub K (sub K (K.mul (K.mul y w) (K.mul y w)) u) x) K.zero = K.mul v w := by
    lib_lc K [h, hw] [K.mul w w, K.add (K.add (K.mul x (K.add (K.mul w x) K.one)) (K.mul u (K.add (K.mul w x) K.one))) (K.mul v w)]
  refine ⟨hx3, ?_⟩
  rw [hx3]
  lib_lc K [hw] [y]

end LibTwoTors

#print axioms LibTwoTors.tauT_on
#print axioms LibTwoTors.tauT_inv
#print axioms LibTwoTors.tauT_chord
