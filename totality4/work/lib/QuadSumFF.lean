/-
  lib/QuadSumFF.lean — T46 shared library, cycle 256: character sums of quadratics (mod p).

  Finite-field data (LibFFSum), q − 1 = n + 1 = 2h, a ≠ 0:
    complete_sq    2a·t = 1, a·ia = 1, e = b t, d = (c − a e²) ia ⇒ a x² + b x + c = a((x + e)² + d)
    quad_sum       Σ_x (a x² + b x + c)^h = −a^h          (Σ_x χ(ax² + bx + c) ≡ −χ(a); mod-p shadow independent of the discriminant)
    quad_points    N(a x² + b x + c) = −a^h
  (ConicFF + CubeShift.sum_add_c; inverses from EulerFF2.inv_ff.)
  Lean 4 core only, no axioms.
-/
import lib.ConicFF

namespace LibQuadSumFF
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibLegHasse

theorem complete_sq {R : Type} (K : CRing R) (a b c t ia x : R) (ht : K.mul (K.mul (castN K 2) a) t = K.one)
    (hia : K.mul a ia = K.one) :
    K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c
      = K.mul a (K.add (K.mul (K.add x (K.mul b t)) (K.add x (K.mul b t)))
          (K.mul (sub K c (K.mul a (K.mul (K.mul b t) (K.mul b t)))) ia)) := by
  have key : K.mul a (K.add (K.mul (K.add x (K.mul b t)) (K.add x (K.mul b t)))
          (K.mul (sub K c (K.mul a (K.mul (K.mul b t) (K.mul b t)))) ia))
      = K.add (K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c)
          (K.add (K.mul (sub K (K.mul (K.mul (castN K 2) a) t) K.one) (K.mul b x))
            (K.mul (sub K (K.mul a ia) K.one) (sub K c (K.mul a (K.mul (K.mul b t) (K.mul b t)))))) := by
    unfold sub; lib_ring
  rw [key, ht, hia]; unfold sub; lib_ring

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- **Σ_x (a x² + b x + c)^h = −a^h** (a ≠ 0). -/
theorem quad_sum (h : Nat) (hn : n + 1 = 2 * h) (a b c : R) (ha : a ≠ K.zero) :
    sum (toSemi K) (fun x => pw K (K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c) h) els = K.neg (pw K a h) := by
  have h2a : K.mul (castN K 2) a ≠ K.zero := fun e => by
    cases hK _ _ e with
    | inl e1 => exact LibSqrtFF.two_ne K h10 n hq h hn e1
    | inr e2 => exact ha e2
  let t := pw K (K.mul (castN K 2) a) n
  let ia := pw K a n
  have ht : K.mul (K.mul (castN K 2) a) t = K.one := LibEulerFF2.inv_ff K n hfer _ h2a
  have hia : K.mul a ia = K.one := LibEulerFF2.inv_ff K n hfer _ ha
  let e := K.mul b t
  let d := K.mul (sub K c (K.mul a (K.mul e e))) ia
  rw [sum_ext (toSemi K) _ (fun x => K.mul (pw K a h) (pw K (K.add (K.mul (K.add x e) (K.add x e)) d) h)) (fun x => by
    rw [complete_sq K a b c t ia x ht hia, LibCentralBinom2.pw_mul])]
  rw [← mulS, LibCubeShift.sum_add_c K els hd hall e (fun y => pw K (K.add (K.mul y y) d) h),
    LibConicFF.conic_sum K hK h10 els hd hall n hlen hfer hq h hn d]
  lib_ring

include hK h10 hd hall hlen hfer hq in
theorem quad_points (h : Nat) (hn : n + 1 = 2 * h) (a b c : R) (ha : a ≠ K.zero) :
    LibPointsMod.NP K els (fun x => K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c) = K.neg (pw K a h) := by
  unfold LibPointsMod.NP
  rw [LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq h hn]
  exact quad_sum K hK h10 els hd hall n hlen hfer hq h hn a b c ha

end LibQuadSumFF

#print axioms LibQuadSumFF.complete_sq
#print axioms LibQuadSumFF.quad_sum
#print axioms LibQuadSumFF.quad_points
