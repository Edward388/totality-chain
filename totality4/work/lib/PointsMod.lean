/-
  lib/PointsMod.lean — T46 shared library, cycle 253: number of affine points on elliptic curves (mod p, general finite field).

  Finite field data (LibFFSum), q − 1 = n + 1 = 2h, N(f) = Σ_x Σ_y [y² = f(x)] (value in K):
    legendre_points   N(x(x−1)(x−λ)) = −(−1)^h Σ_{i ≤ h} C(h,i)² λ^i
    quartic_even      h = 2j: N(x³ + Dx) = −C(2j, j) D^j;   quartic_odd   h odd: N = 0
    sextic_inert      q ≡ 2 (mod 3): N(x³ + D) = 0
  (SqrtCountFF.point_count + LegHasse/QuartHasse/CubeShift. Projective points add the one point at infinity: #E ≡ 1 + N.)
  Lean 4 core only, no axioms.
-/
import lib.SqrtCountFF
import lib.QuartHasse
import lib.CubeShift

namespace LibPointsMod
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

def NP (f : R → R) : R := sum (toSemi K) (fun x => sum (toSemi K) (fun y => indK (toSemi K) (decide (K.mul y y = f x))) els) els

include hK h10 hd hall hlen hfer hq in
theorem legendre_points (h : Nat) (hn : n + 1 = 2 * h) (lam : R) :
    NP K els (LibLegHasse.legF K lam) = K.neg (K.mul (pw K (K.neg K.one) h)
      (sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K lam i)) (rng (h + 1)))) := by
  unfold NP
  rw [LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq h hn]
  exact LibLegHasse.leg_hasse K hK h10 els hd hall n hlen hfer hq h hn lam

include hK h10 hd hall hlen hfer hq in
theorem quartic_even (j : Nat) (hn : n + 1 = 2 * (2 * j)) (D : R) :
    NP K els (LibQuartHasse.qF K D) = K.neg (K.mul (castN K (C (2 * j) j)) (pw K D j)) := by
  unfold NP
  rw [LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq (2 * j) hn]
  exact LibQuartHasse.quart_even K hK h10 els hd hall n hlen hfer hq j hn D

include hK h10 hd hall hlen hfer hq in
theorem quartic_odd (j : Nat) (hn : n + 1 = 2 * (2 * j + 1)) (D : R) : NP K els (LibQuartHasse.qF K D) = K.zero := by
  unfold NP
  rw [LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq (2 * j + 1) hn]
  exact LibQuartHasse.quart_odd K hK h10 els hd hall n hlen hfer hq j hn D

include hK h10 hd hall hlen hfer hq in
theorem sextic_inert (e t h : Nat) (hae : 3 * e = (n + 1) * t + 1) (hn : n + 1 = 2 * h) (D : R) :
    NP K els (fun x => K.add (pw K x 3) D) = K.zero := by
  unfold NP
  rw [LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq h hn]
  exact LibCubeShift.sextic_inert K hK h10 els hd hall n hlen hfer hq e t h hae hn D

end LibPointsMod

#print axioms LibPointsMod.legendre_points
#print axioms LibPointsMod.quartic_even
#print axioms LibPointsMod.quartic_odd
#print axioms LibPointsMod.sextic_inert
