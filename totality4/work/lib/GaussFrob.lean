/-
  lib/GaussFrob.lean — T46 shared library, cycle 56: g^ℓ = (ℓ/p)·g in characteristic ℓ.

  p = 2m + 3 prime, K of odd prime characteristic ℓ = l + 1 (Prime1 l, castN K ℓ = 0, ℓ = 2j + 1), ℓ ≢ 0 (mod p),
  ζ^p = 1, g = Σ_a (a/p) ζ^a (LibGaussSum.gsum):
    pw_castZ_leg     ((a/p))^ℓ = (a/p)         (values are 0, ±1 and ℓ is odd)
    zpow_pow         (ζ^a)^ℓ = ζ^(ℓ a)          (exponents in 𝔽_p)
    gauss_frob       g^ℓ = (ℓ/p) · g
  (built on Frob.frob_sum, CharSum.char_sum_unit. Combined with GaussSum.gauss_sum_sq: (ℓ/p) = (p*)^((ℓ−1)/2).)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussSum

namespace LibGaussFrob
open DetChain LibRing LibSum LibMod LibZp LibEulerCrit LibLeg LibLegSum LibChar LibGaussSum LibCastZ

variable (m : Nat) (hp : Prime1 (k m))
variable {R : Type} (K : CRing R) (ζ : R) (hζ : pw K ζ (k m + 1) = K.one)
variable (l j : Nat) (hl : Prime1 l) (hc : castN K (l + 1) = K.zero) (hj : l + 1 = 2 * j + 1)

include hj in
/-- ((a/p))^ℓ = (a/p). -/
theorem pw_castZ_leg (a : ZN (k m)) : pw K (castZ K (leg m a)) (l + 1) = castZ K (leg m a) := by
  rw [hj]
  rcases leg_cases m a with h | h | h <;> rw [h]
  · show pw K K.zero (2 * j + 1) = K.zero
    show K.mul (pw K K.zero (2 * j)) K.zero = K.zero; lib_ring
  · show pw K (K.add K.one K.zero) (2 * j + 1) = K.add K.one K.zero
    rw [show K.add K.one K.zero = K.one by lib_ring, LibFermat.pw_one]
  · show pw K (K.neg (K.add K.one K.zero)) (2 * j + 1) = K.neg (K.add K.one K.zero)
    rw [show K.add K.one K.zero = K.one by lib_ring]
    show K.mul (pw K (K.neg K.one) (2 * j)) (K.neg K.one) = K.neg K.one
    rw [LibWilson.pw_neg_one_even]; lib_ring

include hζ in
/-- (ζ^a)^ℓ = ζ^(ℓ a). -/
theorem zpow_pow (a : ZN (k m)) :
    pw K (zp m K ζ a) (l + 1) = zp m K ζ ((znR (k m)).mul (mk (k m) (l + 1)) a) := by
  show pw K (pw K ζ a.val) (l + 1) = pw K ζ (md (k m + 1) (md (k m + 1) (l + 1) * a.val))
  rw [md_mul_l (pos (k m)), ← LibEuler.pw_mul_r, show a.val * (l + 1) = (l + 1) * a.val by lib_nat]
  conv => lhs; rw [spec (k m + 1) ((l + 1) * a.val)]
  rw [LibEuler.pw_add_r, LibEuler.pw_mul_r, hζ, LibFermat.pw_one]
  lib_ring

include hp hζ hl hc hj in
/-- **g^ℓ = (ℓ/p) g.** -/
theorem gauss_frob (hcp : mk (k m) (l + 1) ≠ (znR (k m)).zero) :
    pw K (gsum m K ζ) (l + 1) = K.mul (castZ K (leg m (mk (k m) (l + 1)))) (gsum m K ζ) := by
  let F := znR (k m)
  let c := mk (k m) (l + 1)
  let χ : ZN (k m) → R := fun a => castZ K (leg m a)
  unfold gsum
  rw [LibFrob.frob_sum K l hl hc]
  have e1 : ∀ a, pw K (K.mul (χ a) (zp m K ζ a)) (l + 1) = K.mul (χ c) (K.mul (χ (F.mul c a)) (zp m K ζ (F.mul c a))) := by
    intro a
    rw [LibEuler.mul_pw_r, pw_castZ_leg m K l j hj, zpow_pow m K ζ hζ l]
    -- χ(a) = χ(c) χ(c a)
    have : χ a = K.mul (χ c) (χ (F.mul c a)) := by
      show castZ K (leg m a) = K.mul (castZ K (leg m c)) (castZ K (leg m (F.mul c a)))
      have h2 : leg m c * leg m (F.mul c a) = leg m a := by
        rw [leg_mul m hp, show leg m c * (leg m c * leg m a) = (leg m c * leg m c) * leg m a by lib_int,
          LibGaussSq.leg_sq_one m hp c hcp]
        lib_int
      rw [← castZ_mul, h2]
    show K.mul (χ a) (zp m K ζ (F.mul c a)) = K.mul (χ c) (K.mul (χ (F.mul c a)) (zp m K ζ (F.mul c a)))
    rw [this]; lib_ring
  rw [sum_ext (toSemi K) _ _ e1]
  rw [show sum (toSemi K) (fun a => K.mul (χ c) (K.mul (χ (F.mul c a)) (zp m K ζ (F.mul c a)))) (allZN m)
      = K.mul (χ c) (sum (toSemi K) (fun a => K.mul (χ (F.mul c a)) (zp m K ζ (F.mul c a))) (allZN m))
      from (mul_sum (toSemi K) _ _ _).symm]
  rw [char_sum_unit m hp K c hcp (fun b => K.mul (χ b) (zp m K ζ b))]

end LibGaussFrob

#print axioms LibGaussFrob.pw_castZ_leg
#print axioms LibGaussFrob.zpow_pow
#print axioms LibGaussFrob.gauss_frob
