/-
  lib/GaussQR.lean — T46 shared library, cycle 57: quadratic reciprocity via Gauss sums (Euler form, inside a ring K).

  p = 2m + 3 prime, K a ring without zero divisors, characteristic ℓ = 2j + 1 (odd prime, castN K ℓ = 0), 1 ≠ 0, p ≠ 0 in K, ℓ ≢ 0 (mod p),
  if ζ ∈ K has ζ^p = 1, Σ ζ^a = 0 then
    gsum_ne_zero      g ≠ 0
    qr_euler          (ℓ/p) = ((−1/p)·p)^((ℓ−1)/2)     (equality in K, left side via castZ)
  The right side becomes (p*/ℓ) by Euler's criterion in 𝔽_ℓ ⊂ K. (Built on GaussSum.gauss_sum_sq, GaussFrob.gauss_frob.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussFrob

namespace LibGaussQR
open DetChain LibRing LibSum LibMod LibZp LibEulerCrit LibLeg LibLegSum LibChar LibGaussSum LibGaussFrob LibCastZ

variable (m : Nat) (hp : Prime1 (k m))
variable {R : Type} (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero)
variable (ζ : R) (hζ : pw K ζ (k m + 1) = K.one) (hs : sum (toSemi K) (zp m K ζ) (allZN m) = K.zero)
variable (l j : Nat) (hl : Prime1 l) (hc : castN K (l + 1) = K.zero) (hj : l + 1 = 2 * j + 1)
variable (hP : castZ K (Int.ofNat (k m + 1)) ≠ K.zero)

include hp hK h10 hζ hs hP in
theorem gsum_ne_zero : gsum m K ζ ≠ K.zero := by
  intro hg
  have sq := gauss_sum_sq m hp K ζ hζ hs
  rw [hg] at sq
  -- L·P = 0 with L² = 1
  have hL : K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) = K.one := by
    rw [← castZ_mul, LibGaussSq.leg_sq_one m hp _ (LibLegJac.neg_one_ne_zero m)]
    show K.add K.one K.zero = K.one; lib_ring
  have h0 : K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (Int.ofNat (k m + 1))) = K.zero := by
    rw [← sq]; lib_ring
  cases hK _ _ h0 with
  | inl h => exact h10 (by rw [← hL, h]; lib_ring)
  | inr h => exact hP h

include hp hK h10 hζ hs hP hl hc hj in
/-- **Reciprocity (Euler form).** (ℓ/p) = ((−1/p) p)^((ℓ−1)/2) in K. -/
theorem qr_euler (hcp : mk (k m) (l + 1) ≠ (znR (k m)).zero) :
    castZ K (leg m (mk (k m) (l + 1)))
      = pw K (K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (Int.ofNat (k m + 1)))) j := by
  have fr := gauss_frob m hp K ζ hζ l j hl hc hj hcp
  have sq := gauss_sum_sq m hp K ζ hζ hs
  -- (gsum m K ζ)^ℓ = (g²)^j · (gsum m K ζ)
  have e : pw K (gsum m K ζ) (l + 1) = K.mul (pw K (K.mul (gsum m K ζ) (gsum m K ζ)) j) (gsum m K ζ) := by
    rw [hj]
    show K.mul (pw K (gsum m K ζ) (2 * j)) (gsum m K ζ) = _
    rw [LibEuler.pw_mul_r]
    show K.mul (pw K (K.mul (K.mul K.one (gsum m K ζ)) (gsum m K ζ)) j) (gsum m K ζ) = _
    rw [show K.mul (K.mul K.one (gsum m K ζ)) (gsum m K ζ) = K.mul (gsum m K ζ) (gsum m K ζ) by lib_ring]
  rw [e, sq] at fr
  -- ((L P)^j − χ(ℓ)) (gsum m K ζ) = 0
  have z : K.mul (sub K (pw K (K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (Int.ofNat (k m + 1)))) j)
      (castZ K (leg m (mk (k m) (l + 1))))) (gsum m K ζ) = K.zero := by
    have : K.mul (sub K (pw K (K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (Int.ofNat (k m + 1)))) j)
        (castZ K (leg m (mk (k m) (l + 1))))) (gsum m K ζ)
        = sub K (K.mul (pw K (K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (Int.ofNat (k m + 1)))) j) (gsum m K ζ))
            (K.mul (castZ K (leg m (mk (k m) (l + 1)))) (gsum m K ζ)) := by lib_ring
    rw [this, fr]; lib_ring
  cases hK _ _ z with
  | inl h => exact (LibVieta.sub_zero_eq K _ _ h).symm
  | inr h => exact absurd h (gsum_ne_zero m hp K hK h10 ζ hζ hs hP)

end LibGaussQR

#print axioms LibGaussQR.gsum_ne_zero
#print axioms LibGaussQR.qr_euler
