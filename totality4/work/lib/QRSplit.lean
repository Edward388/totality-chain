/-
  lib/QRSplit.lean — T46 shared library, cycle 59: if p ∣ ℓ − 1 then p* = (−1/p)·p is a square mod ℓ.

  Two odd primes p = 2m + 3 (𝔽_p = znR (k m)), ℓ = 2m' + 3 (𝔽_ℓ = znR (k m')), ℓ − 1 = p·e:
    p_star_square      ∃ b ∈ 𝔽_ℓ, b² = (−1/p)·p        (Gauss-sum reciprocity with K = 𝔽_ℓ: (ℓ/p) = (1/p) = 1)
  I.e. for primes ℓ ≡ 1 (mod p), p* is a quadratic residue — the arithmetic version of ℓ splitting in ℚ(√p*) ⊂ ℚ(ζ_p).
  (On top of GaussQR.qr_euler, RootUnity.root_of_unity, EulerCrit.euler_criterion.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussQR
import lib.RootUnity

namespace LibQRSplit
open DetChain LibRing LibSum LibMod LibZp LibEulerCrit LibLeg LibLegSum LibChar LibGaussSum LibGaussQR LibCastZ LibRootUnity

variable (m m' e : Nat) (hp : Prime1 (k m)) (hp' : Prime1 (k m')) (he : k m' = (k m + 1) * e)

include he in
theorem l_mod_p : mk (k m) (k m' + 1) = (znR (k m)).one := by
  apply ext (k m)
  show md (k m + 1) (k m' + 1) = md (k m + 1) 1
  rw [he, show (k m + 1) * e + 1 = 1 + (k m + 1) * e by lib_nat, md_add_mul (pos (k m))]

theorem leg_one_one : leg m (znR (k m)).one = 1 :=
  leg_one m (LibCubicCrit.one_ne_zero' m) (LibFermat.pw_one _ _)

include he in
theorem p_lt_l : k m + 1 < k m' + 1 := by
  have epos := LibRootUnity.e_pos m' (k m + 1) e he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.succ_pred_eq_of_pos epos).symm⟩
  apply Nat.succ_le_succ
  rw [he, show (k m + 1) * (e' + 1) = (k m + 1) + (k m + 1) * e' by lib_nat]
  exact LibGcd.le_add' _ _

include hp hp' he in
/-- **p* is a square mod ℓ.** -/
theorem p_star_square : ∃ b : ZN (k m'),
    (znR (k m')).mul b b = (znR (k m')).mul (castZ (znR (k m')) (leg m ((znR (k m)).neg (znR (k m)).one)))
      (castZ (znR (k m')) (Int.ofNat (k m + 1))) := by
  let K := znR (k m')
  have hq : 2 ≤ k m + 1 := by
    show 2 ≤ 2 * (m + 1) + 1; rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by lib_nat]; exact LibGcd.le_add' 2 _
  obtain ⟨ζ, hζ, _, hgeo⟩ := root_of_unity m' (k m + 1) e hp' he hq
  -- Σ_{a∈𝔽_p} ζ^a = Σ_{i<p} ζ^i = 0
  have hs : sum (toSemi K) (zp m K ζ) (allZN m) = K.zero := by
    unfold allZN
    rw [sum_map]
    rw [sum_ext_mem (toSemi K) _ (fun i => pw K ζ i) _ (fun i hi => by
      show pw K ζ (md (k m + 1) i) = pw K ζ i
      rw [md_of_lt (pos (k m)) (LibBinom.mem_rng hi)])]
    exact hgeo
  have hc : castN K (k m' + 1) = K.zero :=
    eq_zero_of_val (k m') ((LibFermat.castN_val (k m') (k m' + 1)).trans (md_zero_of_dvd (pos (k m')) (LibGcd.dvd_refl' _)))
  have hP : castZ K (Int.ofNat (k m + 1)) ≠ K.zero := by
    intro h0
    have hv := congrArg Subtype.val h0
    have e1 : (castZ K (Int.ofNat (k m + 1))).val = md (k m' + 1) (k m + 1) := LibFermat.castN_val (k m') (k m + 1)
    rw [e1, md_of_lt (pos (k m')) (p_lt_l m m' e he)] at hv
    exact Nat.noConfusion hv
  have hcp : mk (k m) (k m' + 1) ≠ (znR (k m)).zero := by
    rw [l_mod_p m m' e he]; exact LibCubicCrit.one_ne_zero' m
  have qr := qr_euler m hp K (zp_noZD (k m') hp') (LibCubicCrit.one_ne_zero' m') ζ hζ hs (k m') (m' + 1) hp' hc rfl hP hcp
  rw [l_mod_p m m' e he, leg_one_one m] at qr
  have h1 : castZ K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  rw [h1] at qr
  -- L·P ≠ 0
  have hLP : K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (Int.ofNat (k m + 1))) ≠ K.zero := by
    intro h0
    have hL : K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) = K.one := by
      rw [← castZ_mul, LibGaussSq.leg_sq_one m hp _ (LibLegJac.neg_one_ne_zero m)]
      show K.add K.one K.zero = K.one; lib_ring
    cases zp_noZD (k m') hp' _ _ h0 with
    | inl h => exact LibCubicCrit.one_ne_zero' m' (by rw [← hL, h]; lib_ring)
    | inr h => exact hP h
  exact (euler_criterion m' hp' _ hLP).1 qr.symm

end LibQRSplit

#print axioms LibQRSplit.l_mod_p
#print axioms LibQRSplit.p_star_square

#print axioms LibQRSplit.leg_one_one
#print axioms LibQRSplit.p_lt_l
