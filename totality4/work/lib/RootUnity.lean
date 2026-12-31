/-
  lib/RootUnity.lean — T46 shared library, cycle 58: primitive p-th roots of unity in 𝔽_ℓ (p ∣ ℓ − 1).

  ℓ = 2m + 3 prime, 𝔽_ℓ = LibMod.znR (k m), ℓ − 1 = q·e (q ≥ 2):
    geoS, geo_mul        (ζ − 1)·Σ_{i<n} ζ^i = ζ^n − 1        (any commutative ring)
    pow_nontrivial       ∃ g ≠ 0, g^e ≠ 1                    (x^e − 1 has at most e roots, there are qe units)
    root_of_unity        ∃ ζ, ζ^q = 1, ζ ≠ 1, Σ_{i<q} ζ^i = 0
  (The ζ to feed into GaussQR: if q = p divides ℓ − 1, it lies in 𝔽_ℓ.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CubicCrit
import lib.LinComb

namespace LibRootUnity
open DetChain LibRing LibSum LibMod LibZp LibPoly LibEulerCrit LibNonRes LibCubic LibCubicCrit

section Geo
variable {R : Type} (K : CRing R)

def geoS (ζ : R) (n : Nat) : R := sum (toSemi K) (fun i => pw K ζ i) (rng n)

theorem geo_mul (ζ : R) : ∀ n, K.mul (sub K ζ K.one) (geoS K ζ n) = sub K (pw K ζ n) K.one
  | 0 => by show K.mul (sub K ζ K.one) K.zero = sub K K.one K.one; lib_ring
  | n + 1 => by
    unfold geoS
    rw [sum_rng_succ]
    have ih := geo_mul ζ n
    unfold geoS at ih
    show K.mul (sub K ζ K.one) (K.add (sum (toSemi K) (fun i => pw K ζ i) (rng n)) (pw K ζ n)) = sub K (K.mul (pw K ζ n) ζ) K.one
    lib_lc K [ih] [K.one]

end Geo

variable (m q e : Nat) (hp : Prime1 (k m)) (he : k m = q * e) (hq : 2 ≤ q)
include hp he hq

omit hp hq in
theorem e_pos : 0 < e := by
  cases e with
  | zero => rw [show q * 0 = 0 by lib_nat] at he; exact absurd he (by
      show 2 * (m + 1) ≠ 0; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by lib_nat]; exact fun h => Nat.noConfusion h)
  | succ e => exact Nat.succ_le_succ (Nat.zero_le e)

/-- ∃ g ≠ 0, g^e ≠ 1. -/
theorem pow_nontrivial : ∃ g : ZN (k m), g ≠ (F m).zero ∧ pw (F m) g e ≠ (F m).one := by
  let K := F m
  cases some_or_all (fun x => pw K x e = K.one) (nzs m (k m)) with
  | inr h =>
    obtain ⟨x, hx, hn⟩ := h
    exact ⟨x, nz_of_mem m Nat.le.refl hx, hn⟩
  | inl hall =>
    exfalso
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.succ_pred_eq_of_pos (e_pos m q e he)).symm⟩
    have hle := roots_xd m hp e' K.one (one_ne_zero' m) (nzs m (k m)) (dist_nzs m (k m) Nat.le.refl) hall
    rw [len_nzs, he] at hle
    -- q (e'+1) ≤ e' + 1 contradicts q ≥ 2
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by
      obtain ⟨d, hd⟩ := LibGcd.le_dest hq; rw [hd, show 2 + d - 2 = d from LibBinom.sub_add_self 2 d]; lib_nat⟩
    rw [show (q' + 2) * (e' + 1) = (e' + 1 + 1) + (q' * (e' + 1) + e') by lib_nat] at hle
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (e' + 1)) (Nat.le_trans (LibGcd.le_add' _ _) hle))

/-- **Primitive q-th root of unity.** -/
theorem root_of_unity : ∃ ζ : ZN (k m), pw (F m) ζ q = (F m).one ∧ ζ ≠ (F m).one ∧ geoS (F m) ζ q = (F m).zero := by
  let K := F m
  obtain ⟨g, hg0, hg⟩ := pow_nontrivial m q e hp he hq
  refine ⟨pw K g e, ?_, hg, ?_⟩
  · rw [← LibEuler.pw_mul_r, show e * q = k m by rw [he]; lib_nat]
    exact LibFermat.fermat_unit (k m) hp g hg0
  · have h1 : K.mul (sub K (pw K g e) K.one) (geoS K (pw K g e) q) = K.zero := by
      rw [geo_mul, ← LibEuler.pw_mul_r, show e * q = k m by rw [he]; lib_nat, LibFermat.fermat_unit (k m) hp g hg0]
      lib_ring
    cases zp_noZD (k m) hp _ _ h1 with
    | inl h => exact absurd (LibVieta.sub_zero_eq K _ _ h) hg
    | inr h => exact h

end LibRootUnity

#print axioms LibRootUnity.geo_mul
#print axioms LibRootUnity.pow_nontrivial
#print axioms LibRootUnity.root_of_unity

#print axioms LibRootUnity.e_pos
