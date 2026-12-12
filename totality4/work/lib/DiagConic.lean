/-
  lib/DiagConic.lean — T46 shared library, cycle 394 (G68): number of points of the diagonal quadratic form ax² + by² = c.

  Finite field data, q − 1 = n + 1 = 2h, integer-valued χ, 2 invertible, aw = 1, bv = 1, c ≠ 0:
    diag_count    #{(x, y) : ax² + by² = c} = q − χ(−ab)
  (Multiply by b⁻¹: y² = −ab⁻¹x² + cb⁻¹, QuadConic.conic_count; −ab⁻¹ = −ab·(b⁻¹)², χ(square) = 1.)
  Lean 4 core only, no axioms.
-/
import lib.CircDet

namespace LibDiagConic
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **#{(x, y) : ax² + by² = c} = q − χ(−ab).** -/
theorem diag_count (u a b c w v : R) (hu : K.mul (K.add K.one K.one) u = K.one) (ha : K.mul a w = K.one)
    (hb : K.mul b v = K.one) (hc : c ≠ K.zero) :
    Int.ofNat (sum natS (fun x => (filt (fun y => decide (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)) = c)) els).length) els)
      = Int.add (Int.ofNat (n + 2)) (Int.neg (chi K h (K.neg (K.mul a b)))) := by
  have ne_of_inv : ∀ s t : R, K.mul s t = K.one → s ≠ K.zero := fun s t hst e => h10 (by rw [← hst, e]; lib_ring)
  have ne_of_inv' : ∀ s t : R, K.mul s t = K.one → t ≠ K.zero := fun s t hst e => h10 (by rw [← hst, e]; lib_ring)
  let A := K.neg (K.mul a v)
  let C := K.mul c v
  have e : ∀ x, (filt (fun y => decide (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)) = c)) els).length
      = cntSq K els (LibQuadConic.qf K A K.zero C x) := by
    intro x
    unfold cntSq
    rw [LibCircleCount.filt_congr _ _ (fun y => LibGS.decide_congr
      (p := K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)) = c) (q := K.mul y y = LibQuadConic.qf K A K.zero C x)
      (fun e1 => by
        have s1 : K.mul y y = K.mul (K.mul b v) (K.mul y y) := by rw [hb]; lib_ring
        rw [s1, show K.mul (K.mul b v) (K.mul y y)
            = K.add (K.mul v (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)))) (K.neg (K.mul (K.mul a v) (K.mul x x))) by lib_ring,
          e1]
        show _ = K.add (K.add (K.mul (K.neg (K.mul a v)) (K.mul x x)) (K.mul K.zero x)) (K.mul c v)
        lib_ring)
      (fun e2 => by
        rw [e2]
        show K.add (K.mul a (K.mul x x)) (K.mul b (K.add (K.add (K.mul (K.neg (K.mul a v)) (K.mul x x)) (K.mul K.zero x)) (K.mul c v))) = c
        rw [show K.add (K.mul a (K.mul x x)) (K.mul b (K.add (K.add (K.mul (K.neg (K.mul a v)) (K.mul x x)) (K.mul K.zero x)) (K.mul c v)))
            = K.add (K.add (K.mul a (K.mul x x)) (K.neg (K.mul (K.mul b v) (K.mul a (K.mul x x))))) (K.mul (K.mul b v) c) by lib_ring, hb]
        lib_ring)) els]
  rw [sum_ext natS _ _ e]
  have hu' : K.mul (K.add A A) (K.neg (K.mul (K.mul u w) b)) = K.one := by
    have : K.mul (K.add A A) (K.neg (K.mul (K.mul u w) b))
        = K.mul (K.mul (K.mul (K.add K.one K.one) u) (K.mul a w)) (K.mul b v) := by
      show K.mul (K.add (K.neg (K.mul a v)) (K.neg (K.mul a v))) _ = _; lib_ring
    rw [this, hu, ha, hb]; lib_ring
  have h2 : K.add K.one K.one ≠ K.zero := ne_of_inv _ _ hu
  have hD : LibQuadConic.disc K A K.zero C ≠ K.zero := by
    unfold LibQuadConic.disc
    rw [show K.add (K.mul K.zero K.zero) (K.neg (K.mul (K.add (K.add A A) (K.add A A)) C))
        = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul a c)) (K.mul v v) by
      show K.add (K.mul K.zero K.zero) (K.neg (K.mul (K.add (K.add (K.neg (K.mul a v)) (K.neg (K.mul a v)))
        (K.add (K.neg (K.mul a v)) (K.neg (K.mul a v)))) (K.mul c v))) = _
      lib_ring]
    have hv := ne_of_inv' _ _ hb
    exact LibNoZD.mul_ne K hK (LibNoZD.mul_ne K hK (LibNoZD.mul_ne K hK h2 h2) (LibNoZD.mul_ne K hK (ne_of_inv _ _ ha) hc))
      (LibNoZD.mul_ne K hK hv hv)
  rw [LibQuadConic.conic_count K hK h10 els hd hall n hlen hfer hq h hn A K.zero C _ hu' hD]
  have hA : A = K.mul (K.neg (K.mul a b)) (K.mul v v) := by
    show K.neg (K.mul a v) = _
    rw [show K.mul (K.neg (K.mul a b)) (K.mul v v) = K.neg (K.mul (K.mul a v) (K.mul b v)) by lib_ring, hb]; lib_ring
  rw [hA, chi_mul K hK h10 els hd hall n hlen hfer h hn, chi_sq K n hfer h hn v (ne_of_inv' _ _ hb) hK]
  generalize chi K h (K.neg (K.mul a b)) = z
  show Int.ofNat (n + 2) + -(z * 1) = Int.ofNat (n + 2) + -z; lib_int

end LibDiagConic

#print axioms LibDiagConic.diag_count
