/-
  lib/ConicFF.lean — T46 shared library, cycle 255: point count of a conic (mod p).

  Finite-field data (LibFFSum), q − 1 = n + 1 = 2h:
    conic_sum      for all c: Σ_x (x² + c)^h = −1
    conic_points   N(x² + c) = Σ_x Σ_y [y² = x² + c] = −1      (actual count is q − 1 for c ≠ 0, 2q − 1 for c = 0)
  Lean 4 core only, no axioms.
-/
import lib.PointsMod

namespace LibConicFF
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibLegHasse

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

omit [DecidableEq R] in
theorem expandC (c x : R) (h : Nat) :
    pw K (K.add (K.mul x x) c) h = sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (pw K c (h - i))) (pw K x (i + i))) (rng (h + 1)) := by
  rw [binom K (K.mul x x) c h]
  apply sum_ext (toSemi K); intro i
  unfold LibBinom.T
  rw [LibCentralBinom2.pw_mul, LibEuler.pw_add_r]; lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **Σ_x (x² + c)^h = −1.** -/
theorem conic_sum (h : Nat) (hn : n + 1 = 2 * h) (c : R) :
    sum (toSemi K) (fun x => pw K (K.add (K.mul x x) c) h) els = K.neg K.one := by
  rw [sum_ext (toSemi K) _ _ (fun x => expandC K c x h), sum_swap (toSemi K)]
  rw [sum_ext (toSemi K) _ (fun i => K.mul (K.mul (castN K (C h i)) (pw K c (h - i)))
      (sum (toSemi K) (fun x => pw K x (i + i)) els)) (fun i => (mulS K _ _ _).symm)]
  rw [sum_single K _ h (h + 1) (Nat.lt_succ_self h) (fun i hi hne => by
    have hlt : i < h := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hne
    rw [powsum_low K hK h10 els hd hall n hlen hfer hq (i + i) (by
      rw [hn, show 2 * h = h + h by lib_nat]; exact Nat.add_lt_add hlt hlt)]
    lib_ring)]
  rw [show h + h = (n + 1) * (0 + 1) by rw [hn]; lib_nat, powsum_div K els hd hall n hlen hfer hq 0,
    LibFermat.C_self, LibNatSub.sub_eq_zero (Nat.le_refl h)]
  show K.mul (K.mul (castN K 1) K.one) (K.neg K.one) = K.neg K.one; lib_ring

include hK h10 hd hall hlen hfer hq in
theorem conic_points (h : Nat) (hn : n + 1 = 2 * h) (c : R) :
    LibPointsMod.NP K els (fun x => K.add (K.mul x x) c) = K.neg K.one := by
  unfold LibPointsMod.NP
  rw [LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq h hn]
  exact conic_sum K hK h10 els hd hall n hlen hfer hq h hn c

end LibConicFF

#print axioms LibConicFF.expandC
#print axioms LibConicFF.conic_sum
#print axioms LibConicFF.conic_points
