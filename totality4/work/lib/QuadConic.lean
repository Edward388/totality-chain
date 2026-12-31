/-
  lib/QuadConic.lean — T46 shared library, cycle 372 (G46, G47): character sums of quadratics and point counts of conics (a, b, c form).

  finite field data, q − 1 = n + 1 = 2h, integer-valued χ, (2a)u = 1, D = b² − 4ac:
    disc_eq        −(2cu − b²u²) = D u²
    sum_ne         D ≠ 0 ⇒ Σ_x χ(ax² + bx + c) = −χ(a)
    sum_zero       D = 0 ⇒ Σ_x χ(ax² + bx + c) = (q − 1) χ(a)
    conic_count    D ≠ 0 ⇒ #{(x, y) : y² = ax² + bx + c} = q − χ(a)
  Lean 4 core only, no axioms.
-/
import lib.QuadRoots

namespace LibQuadConic
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Discriminant b² − 4ac. -/
def disc (a b c : R) : R := K.add (K.mul b b) (K.neg (K.mul (K.add (K.add a a) (K.add a a)) c))

/-- The quadratic ax² + bx + c. -/
def qf (a b c x : R) : R := K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c

/-- Constant of the completed square e = 2cu − b²u². -/
def ee (b c u : R) : R := K.add (K.mul (K.add c c) u) (K.neg (K.mul (K.mul b u) (K.mul b u)))

omit [DecidableEq R] in
theorem disc_eq (a b c u : R) (hu : K.mul (K.add a a) u = K.one) :
    K.neg (ee K b c u) = K.mul (disc K a b c) (K.mul u u) := by
  have e3 : K.mul (disc K a b c) (K.mul u u)
      = K.add (K.mul (K.mul b u) (K.mul b u)) (K.neg (K.mul (K.mul (K.add c c) u) (K.mul (K.add a a) u))) := by
    unfold disc; lib_ring
  rw [e3, hu]; unfold ee; lib_ring

omit [DecidableEq R] in
theorem qf_eq (a b c u : R) (hu : K.mul (K.add a a) u = K.one) (x : R) :
    qf K a b c x = K.mul a (K.add (K.mul (K.add x (K.mul b u)) (K.add x (K.mul b u))) (ee K b c u)) :=
  LibQuadPolyChi.complete_sq K a b c u hu x

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **D ≠ 0 ⇒ Σ_x χ(ax² + bx + c) = −χ(a).** -/
theorem sum_ne (a b c u : R) (hu : K.mul (K.add a a) u = K.one) (hD : disc K a b c ≠ K.zero) :
    sum (toSemi LibInt.intR) (fun x => chi K h (qf K a b c x)) els = Int.neg (chi K h a) := by
  have hu0 : u ≠ K.zero := fun e => h10 (by rw [← hu, e]; lib_ring)
  have he : ee K b c u ≠ K.zero := fun e => by
    have h1 := disc_eq K a b c u hu
    rw [e, show K.neg K.zero = K.zero by lib_ring] at h1
    cases hK _ _ h1.symm with
    | inl e1 => exact hD e1
    | inr e2 => exact LibNoZD.mul_ne K hK hu0 hu0 e2
  exact LibQuadPolyChi.quad_poly_ne K hK h10 els hd hall n hlen hfer hq h hn a (K.mul b u) (ee K b c u) he
    (fun x => qf K a b c x) (qf_eq K a b c u hu)

include hK h10 hd hall hlen hfer hn in
/-- **D = 0 ⇒ Σ_x χ(ax² + bx + c) = (q − 1)χ(a).** -/
theorem sum_zero (a b c u : R) (hu : K.mul (K.add a a) u = K.one) (hD : disc K a b c = K.zero) :
    sum (toSemi LibInt.intR) (fun x => chi K h (qf K a b c x)) els = Int.mul (chi K h a) (Int.ofNat (n + 1)) := by
  have he : ee K b c u = K.zero := by
    have h1 := disc_eq K a b c u hu
    rw [hD, show K.mul K.zero (K.mul u u) = K.zero by lib_ring] at h1
    rw [show ee K b c u = K.neg (K.neg (ee K b c u)) by lib_ring, h1]; lib_ring
  exact LibQuadPolyChi.quad_poly_zero K hK h10 els hd hall n hlen hfer h hn a (K.mul b u)
    (fun x => qf K a b c x) (fun x => by rw [qf_eq K a b c u hu x, he])

include hK h10 hd hall hlen hfer hq hn in
/-- **D ≠ 0 ⇒ #{(x, y) : y² = ax² + bx + c} = q − χ(a).** -/
theorem conic_count (a b c u : R) (hu : K.mul (K.add a a) u = K.one) (hD : disc K a b c ≠ K.zero) :
    Int.ofNat (sum natS (fun x => cntSq K els (qf K a b c x)) els) = Int.add (Int.ofNat (n + 2)) (Int.neg (chi K h a)) := by
  rw [point_count_Z K hK h10 els hd hall n hlen hfer hq h hn (fun x => qf K a b c x),
    sum_ne K hK h10 els hd hall n hlen hfer hq h hn a b c u hu hD]

end LibQuadConic

#print axioms LibQuadConic.disc_eq
#print axioms LibQuadConic.sum_ne
#print axioms LibQuadConic.sum_zero
#print axioms LibQuadConic.conic_count

#print axioms LibQuadConic.qf_eq
