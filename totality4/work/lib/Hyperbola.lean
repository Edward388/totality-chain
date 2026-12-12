/-
  lib/Hyperbola.lean — T46 shared library, cycle 403 (G78): number of points on the hyperbola x² − y² = c.

  Finite-field data, q − 1 = n + 1 = 2h, integer-valued χ, 2 invertible, c ≠ 0:
    hyp_count    #{(x, y) : x² − y² = c} = q − 1
  (DiagConic.diag_count with a = 1, b = −1; χ(−(1·(−1))) = χ(1) = 1.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionTr2

namespace LibHyperbola
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **#{(x, y) : x² − y² = c} = q − 1.** -/
theorem hyp_count (u c : R) (hu : K.mul (K.add K.one K.one) u = K.one) (hc : c ≠ K.zero) :
    Int.ofNat (sum natS (fun x => (filt (fun y => decide (K.add (K.mul x x) (K.neg (K.mul y y)) = c)) els).length) els)
      = Int.ofNat (n + 1) := by
  have e : ∀ x, (filt (fun y => decide (K.add (K.mul x x) (K.neg (K.mul y y)) = c)) els).length
      = (filt (fun y => decide (K.add (K.mul K.one (K.mul x x)) (K.mul (K.neg K.one) (K.mul y y)) = c)) els).length := by
    intro x
    rw [LibCircleCount.filt_congr _ _ (fun y => LibGS.decide_congr
      (p := K.add (K.mul x x) (K.neg (K.mul y y)) = c)
      (q := K.add (K.mul K.one (K.mul x x)) (K.mul (K.neg K.one) (K.mul y y)) = c)
      (fun e1 => by rw [← e1]; lib_ring) (fun e2 => by rw [← e2]; lib_ring)) els]
  rw [sum_ext natS _ _ e]
  rw [LibDiagConic.diag_count K hK h10 els hd hall n hlen hfer hq h hn u K.one (K.neg K.one) c K.one (K.neg K.one)
    hu (by lib_ring) (by lib_ring) hc]
  rw [show K.neg (K.mul K.one (K.neg K.one)) = K.one by lib_ring, LibChiShift.chi_one K h10 h]
  show Int.ofNat (n + 2) + -1 = Int.ofNat (n + 1); lib_int

end LibHyperbola

#print axioms LibHyperbola.hyp_count
