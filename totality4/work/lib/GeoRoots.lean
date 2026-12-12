/-
  lib/GeoRoots.lean — T46 shared library (G1641): sums of roots of unity in a ring without zero divisors.

    geo_zero      w^m = 1, w ≠ 1 ⇒ Σ_{i<m} w^i = 0
    geo_tail      w^(n+2) = 1, w ≠ 1 ⇒ Σ_{j≤n} w^(j+1) = −1
    conj_pow_sum  ζ^ℓ = 1, ζ^a ≠ 1 ⇒ Σ_{j=1}^{ℓ−1} (ζ^j)^a = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RootUnity
import lib.Euler

namespace LibGeoRoots
open DetChain LibRing LibSum LibSemi LibRootUnity

variable {R : Type} (K : CRing R) (hK : NoZD K)

include hK in
theorem geo_zero (w : R) (m : Nat) (hw : pw K w m = K.one) (h1 : w ≠ K.one) : geoS K w m = K.zero := by
  have e := geo_mul K w m
  rw [hw] at e
  have e' : K.mul (sub K w K.one) (geoS K w m) = K.zero := e.trans (by unfold sub; lib_ring)
  cases hK _ _ e' with
  | inl e1 =>
    have e2 : w = K.add (sub K w K.one) K.one := by unfold sub; lib_ring
    rw [e1] at e2
    exact absurd (e2.trans (by lib_ring)) h1
  | inr e2 => exact e2

theorem sum_shift (w : R) : ∀ n, sum (toSemi K) (fun j => pw K w (j + 1)) (rng n) = K.mul w (geoS K w n)
  | 0 => by show K.zero = K.mul w K.zero; lib_ring
  | n + 1 => by
    rw [sum_rng_succ (toSemi K), sum_shift w n]
    unfold geoS; rw [sum_rng_succ (toSemi K)]
    show K.add (K.mul w (sum (toSemi K) (fun i => pw K w i) (rng n))) (K.mul (pw K w n) w)
      = K.mul w (K.add (sum (toSemi K) (fun i => pw K w i) (rng n)) (pw K w n))
    generalize sum (toSemi K) (fun i => pw K w i) (rng n) = s; generalize pw K w n = u; lib_ring

theorem shift_geo (w : R) : ∀ m, K.add (K.mul w (geoS K w m)) K.one = geoS K w (m + 1)
  | 0 => by
    unfold geoS; rw [sum_rng_succ (toSemi K)]
    show K.add (K.mul w K.zero) K.one = K.add K.zero K.one; lib_ring
  | m + 1 => by
    have ih := shift_geo w m
    have h1 : geoS K w (m + 1) = K.add (geoS K w m) (pw K w m) := sum_rng_succ (toSemi K) _ m
    have h2 : geoS K w (m + 1 + 1) = K.add (geoS K w (m + 1)) (pw K w (m + 1)) := sum_rng_succ (toSemi K) _ (m + 1)
    rw [h2, h1]; rw [h1] at ih
    show K.add (K.mul w (K.add (geoS K w m) (pw K w m))) K.one = K.add (K.add (geoS K w m) (pw K w m)) (K.mul (pw K w m) w)
    generalize geoS K w m = G at ih ⊢; generalize pw K w m = P at ih ⊢
    have e : K.add (K.mul w (K.add G P)) K.one = K.add (K.add (K.mul w G) K.one) (K.mul w P) := by lib_ring
    rw [e, ih]; lib_ring

include hK in
/-- **Σ_{j=1}^{ℓ−1} w^j = −1.** -/
theorem geo_tail (n : Nat) (w : R) (hw : pw K w (n + 2) = K.one) (h1 : w ≠ K.one) :
    sum (toSemi K) (fun j => pw K w (j + 1)) (rng (n + 1)) = K.neg K.one := by
  have e := geo_zero K hK w (n + 2) hw h1
  have h := shift_geo K w (n + 1)
  rw [e] at h
  rw [sum_shift K w (n + 1)]
  have e2 : K.mul w (geoS K w (n + 1)) = K.add (K.add (K.mul w (geoS K w (n + 1))) K.one) (K.neg K.one) := by
    generalize K.mul w (geoS K w (n + 1)) = u; lib_ring
  rw [e2, h]; lib_ring

include hK in
/-- **Σ_{j=1}^{ℓ−1} (ζ^j)^a = −1 when ζ^a ≠ 1.** -/
theorem conj_pow_sum (n : Nat) (ζ : R) (hζ : pw K ζ (n + 2) = K.one) (a : Nat) (ha : pw K ζ a ≠ K.one) :
    sum (toSemi K) (fun j => pw K (pw K ζ (j + 1)) a) (rng (n + 1)) = K.neg K.one := by
  rw [sum_ext (toSemi K) _ (fun j => pw K (pw K ζ a) (j + 1)) (fun j => by
    rw [← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, Nat.mul_comm])]
  refine geo_tail K hK n (pw K ζ a) ?_ ha
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hζ]; exact LibFermat.pw_one K a

end LibGeoRoots

#print axioms LibGeoRoots.geo_zero
#print axioms LibGeoRoots.sum_shift
#print axioms LibGeoRoots.shift_geo
#print axioms LibGeoRoots.geo_tail
#print axioms LibGeoRoots.conj_pow_sum
