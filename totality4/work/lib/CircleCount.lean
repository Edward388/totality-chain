/-
  lib/CircleCount.lean — T46 shared library, cycle 381 (G60): number of points on the unit circle over a finite field.

  Finite field data, q − 1 = n + 1 = 2h, integer χ, 2 invertible:
    filt_congr     pointwise equal predicates give equal filt
    circle_count   #{(x, y) : x² + y² = 1} = q − χ(−1)
  (QuadConic.conic_count with a = −1, b = 0, c = 1, discriminant 4 ≠ 0.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionCH

namespace LibCircleCount
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

theorem filt_congr {A : Type} (p q : A → Bool) (hpq : ∀ a, p a = q a) : ∀ l : List A, filt p l = filt q l
  | [] => rfl
  | a :: l => by
    show cond (p a) (a :: filt p l) (filt p l) = cond (q a) (a :: filt q l) (filt q l)
    rw [hpq a, filt_congr p q hpq l]

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **#{(x, y) : x² + y² = 1} = q − χ(−1).** -/
theorem circle_count (u : R) (hu : K.mul (K.add K.one K.one) u = K.one) :
    Int.ofNat (sum natS (fun x => (filt (fun y => decide (K.add (K.mul x x) (K.mul y y) = K.one)) els).length) els)
      = Int.add (Int.ofNat (n + 2)) (Int.neg (chi K h (K.neg K.one))) := by
  have e : ∀ x, (filt (fun y => decide (K.add (K.mul x x) (K.mul y y) = K.one)) els).length
      = cntSq K els (LibQuadConic.qf K (K.neg K.one) K.zero K.one x) := by
    intro x
    unfold cntSq
    rw [filt_congr _ _ (fun y => LibGS.decide_congr
      (p := K.add (K.mul x x) (K.mul y y) = K.one) (q := K.mul y y = LibQuadConic.qf K (K.neg K.one) K.zero K.one x)
      (fun e1 => by
        unfold LibQuadConic.qf
        rw [show K.mul y y = K.add (K.add (K.mul x x) (K.mul y y)) (K.neg (K.mul x x)) by lib_ring, e1]; lib_ring)
      (fun e2 => by
        rw [e2]; unfold LibQuadConic.qf; lib_ring)) els]
  rw [sum_ext natS _ _ e]
  have hu' : K.mul (K.add (K.neg K.one) (K.neg K.one)) (K.neg u) = K.one :=
    Eq.trans (by lib_ring) hu
  have h2 : K.add K.one K.one ≠ K.zero := fun e2 => h10 (by rw [← hu, e2]; lib_ring)
  have hD : LibQuadConic.disc K (K.neg K.one) K.zero K.one ≠ K.zero := by
    unfold LibQuadConic.disc
    rw [show K.add (K.mul K.zero K.zero) (K.neg (K.mul (K.add (K.add (K.neg K.one) (K.neg K.one))
      (K.add (K.neg K.one) (K.neg K.one))) K.one)) = K.mul (K.add K.one K.one) (K.add K.one K.one) by lib_ring]
    exact LibNoZD.mul_ne K hK h2 h2
  exact LibQuadConic.conic_count K hK h10 els hd hall n hlen hfer hq h hn (K.neg K.one) K.zero K.one (K.neg u) hu' hD

end LibCircleCount

#print axioms LibCircleCount.filt_congr
#print axioms LibCircleCount.circle_count
