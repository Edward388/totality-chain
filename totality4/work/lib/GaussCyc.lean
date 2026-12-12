/-
  lib/GaussCyc.lean — T46 shared library (G1658): the quadratic Gauss sum as an element of ℤ[ζ_ℓ],
  g = Σ_{a ∈ 𝔽_ℓ} (a/ℓ) ζ^a, satisfies g² = (−1/ℓ)·ℓ (ℓ = n + 2 = k m + 1 prime, n ≥ 1).

    geo_ell_zero   1 + ζ + … + ζ^(ℓ−1) = 0 in ℤ[ζ_ℓ]
    zsum_zero      Σ_{a ∈ 𝔽_ℓ} ζ^a = 0
    gauss_cyc      g² = (−1/ℓ)·ℓ
  Built on LibGaussSum.gauss_sum_sq (any ring with ζ^ℓ = 1 and Σ ζ^a = 0).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussSum
import lib.CycUnit

namespace LibGaussCyc
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibRootUnity LibMod LibLegSum

variable (n : Nat)

theorem geo_ell_zero (hn : 1 ≤ n) : geoS (phiR n) (tt LibInt.intR n) (n + 2) = (phiR n).zero := by
  refine LibCycUnit.phi_cancel n hn _ ?_
  rw [geo_mul, LibPhiProj.t_pow_phi n hn]; unfold sub; lib_ring

theorem zsum_zero (hn : 1 ≤ n) (m : Nat) (hm : n + 1 = LibEulerCrit.k m) :
    sum (toSemi (phiR n)) (LibGaussSum.zp m (phiR n) (tt LibInt.intR n)) (allZN m) = (phiR n).zero := by
  unfold allZN
  rw [sum_map]
  refine Eq.trans (sum_ext_mem (toSemi (phiR n)) _ (fun i => pw (phiR n) (tt LibInt.intR n) i) _ (fun i hi => ?_)) ?_
  · show pw (phiR n) (tt LibInt.intR n) (md (LibEulerCrit.k m + 1) i) = _
    rw [md_of_lt (pos (LibEulerCrit.k m)) (LibBinom.mem_rng hi)]
  · rw [← hm]; exact geo_ell_zero n hn

/-- **g² = (−1/ℓ)·ℓ in ℤ[ζ_ℓ].** -/
theorem gauss_cyc (hn : 1 ≤ n) (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (hm : n + 1 = LibEulerCrit.k m) :
    (phiR n).mul (LibGaussSum.gsum m (phiR n) (tt LibInt.intR n)) (LibGaussSum.gsum m (phiR n) (tt LibInt.intR n))
      = (phiR n).mul (castZ (phiR n) (LibLeg.leg m ((znR (LibEulerCrit.k m)).neg (znR (LibEulerCrit.k m)).one)))
          (castZ (phiR n) (Int.ofNat (LibEulerCrit.k m + 1))) := by
  have hz : pw (phiR n) (tt LibInt.intR n) (LibEulerCrit.k m + 1) = (phiR n).one := by
    rw [← hm]; exact LibPhiProj.t_pow_phi n hn
  exact LibGaussSum.gauss_sum_sq m hp (phiR n) (tt LibInt.intR n) hz (zsum_zero n hn m hm)

end LibGaussCyc

#print axioms LibGaussCyc.geo_ell_zero
#print axioms LibGaussCyc.zsum_zero
#print axioms LibGaussCyc.gauss_cyc
