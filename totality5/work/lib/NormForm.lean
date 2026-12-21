/-
  lib/NormForm.lean — T46 shared library, cycle 348 (G24): number of points of a norm form.

  Finite field data, q − 1 = n + 1 = 2h, integer χ:
    norm_form_count   a ≠ 0, c ≠ 0 ⇒ #{(x, y) : x² = c + a y²} = q − χ(a)
  (x² − a y² = c. QuadCharFF.point_count_Z and QuadPolyChi.quad_poly_ne (e = c a⁻¹ ≠ 0).)
  Lean 4 core only, no axioms.
-/
import lib.DetBlock
import lib.QuadPolyChi

namespace LibNormForm
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **#{(x, y) : x² − a y² = c} = q − χ(a)** (a, c ≠ 0). -/
theorem norm_form_count (a c : R) (ha : a ≠ K.zero) (hc : c ≠ K.zero) :
    Int.ofNat (sum natS (fun y => cntSq K els (K.add c (K.mul a (K.mul y y)))) els)
      = Int.add (Int.ofNat (n + 2)) (Int.neg (chi K h a)) := by
  rw [point_count_Z K hK h10 els hd hall n hlen hfer hq h hn (fun y => K.add c (K.mul a (K.mul y y)))]
  let ai := pw K a n
  have hai : K.mul a ai = K.one := by
    rw [← hfer a ha]; show K.mul a (pw K a n) = K.mul (pw K a n) a; exact K.mul_comm _ _
  have he : K.mul c ai ≠ K.zero := fun e => hc (by
    calc c = K.mul (K.mul c ai) a := by rw [K.mul_assoc, K.mul_comm ai a, hai]; lib_ring
      _ = K.zero := by rw [e]; lib_ring)
  rw [LibQuadPolyChi.quad_poly_ne K hK h10 els hd hall n hlen hfer hq h hn a K.zero (K.mul c ai) he
    (fun y => K.add c (K.mul a (K.mul y y))) (fun y => by
      show K.add c (K.mul a (K.mul y y)) = K.mul a (K.add (K.mul (K.add y K.zero) (K.add y K.zero)) (K.mul c ai))
      calc K.add c (K.mul a (K.mul y y)) = K.add (K.mul c K.one) (K.mul a (K.mul y y)) := by lib_ring
        _ = K.add (K.mul c (K.mul a ai)) (K.mul a (K.mul y y)) := by rw [hai]
        _ = _ := by lib_ring)]

end LibNormForm

#print axioms LibNormForm.norm_form_count
