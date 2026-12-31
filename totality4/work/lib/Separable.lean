/-
  lib/Separable.lean — T46 shared library, cycle 196: separability — if f and f′ are coprime there is no double root.

    lin r                X − r
    double_root_zero     f = (X − r)² g ⇒ f(r) = 0, f′(r) = 0
    no_double_root       bezB u f v (D f) = true (1 ≠ 0) ⇒ f is not of the form (X − r)² g
  Lean 4 core only, no axioms.
-/
import lib.PolyDeriv
import lib.PolyCoprime

namespace LibSep
open DetChain LibRing LibPoly LibPolyD LibPolyCop

variable {R : Type} (K : CRing R)

def lin (r : R) : List R := [K.neg r, K.one]

theorem ev_lin (r x : R) : ev K (lin K r) x = K.add x (K.neg r) := by
  show K.add (K.neg r) (K.mul x (K.add K.one (K.mul x K.zero))) = _; lib_ring

theorem double_root_zero (r : R) (g : List R) :
    ev K (mulP K (mulP K (lin K r) (lin K r)) g) r = K.zero ∧
    ev K (D K (mulP K (mulP K (lin K r) (lin K r)) g)) r = K.zero := by
  have h0 : ev K (lin K r) r = K.zero := by rw [ev_lin]; lib_ring
  constructor
  · rw [ev_mulP, ev_mulP, h0]; lib_ring
  · rw [leibniz, leibniz, ev_mulP, h0]; lib_ring

variable [DecidableEq R]

/-- **f, f′ coprime ⇒ no double root.** -/
theorem no_double_root (h10 : K.one ≠ K.zero) (u v : List R) (r : R) (g : List R)
    (h : bezB K u (mulP K (mulP K (lin K r) (lin K r)) g) v (D K (mulP K (mulP K (lin K r) (lin K r)) g)) = true) : False := by
  have ⟨h1, h2⟩ := double_root_zero K r g
  exact no_common_root K u _ v _ h h10 r h1 h2

end LibSep

#print axioms LibSep.double_root_zero
#print axioms LibSep.no_double_root

#print axioms LibSep.ev_lin
