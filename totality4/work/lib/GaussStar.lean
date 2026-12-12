/-
  lib/GaussStar.lean — T46 shared library (G1659): norms of constants and of the quadratic Gauss sum in ℤ[ζ_ℓ]
  (ℓ = n + 2 = k m + 1 prime, n ≥ 1).

    mono_inj      the constants embed: c ↦ c·1 is injective
    norm_const    N(c) = c^(ℓ−1)
    gauss_norm    N(g)·N(g) = ((−1/ℓ)·ℓ)^(ℓ−1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussCyc
import lib.NormModEll

namespace LibGaussStar
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibHeckeHom LibVandEval

variable (n : Nat)

theorem mono_inj (a b : Int) (h : mono LibInt.intR n 0 a = mono LibInt.intR n 0 b) : a = b := by
  have ea := LibNormDivP.evq_mono LibInt.intR LibInt.intR n (castZ LibInt.intR) (castZ_hom LibInt.intR) 0 a
  have eb := LibNormDivP.evq_mono LibInt.intR LibInt.intR n (castZ LibInt.intR) (castZ_hom LibInt.intR) 0 b
  rw [LibTraceGal.castZ_int] at ea eb
  rw [← ea, ← eb, h]

/-- **N(c) = c^(ℓ−1).** -/
theorem norm_const (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (c : Int) :
    nP n (mono LibInt.intR n 0 c) = pw LibInt.intR c (n + 1) := by
  refine mono_inj n _ _ ((LibConjProd.conj_prod n hn hl _).symm.trans ?_)
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  rw [show mono LibInt.intR n 0 (pw LibInt.intR c (n + 1)) = pw (phiR n) (mono LibInt.intR n 0 c) (n + 1) from
    LibFrobCyc.hom_pw LibInt.intR (phiR n) _ hm c (n + 1), ← LibNormModEll.pF_const (phiR n), LibConjProd.cprod]
  refine LibConjProd.pF_ext (phiR n) (n + 1) _ _ (fun j _ => ?_)
  rw [sig_c, LibTraceGal.castZ_phi]

/-- **N(g)² = ((−1/ℓ)ℓ)^(ℓ−1).** -/
theorem gauss_norm (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m))
    (hm : n + 1 = LibEulerCrit.k m) :
    LibInt.intR.mul (nP n (LibGaussSum.gsum m (phiR n) (tt LibInt.intR n))) (nP n (LibGaussSum.gsum m (phiR n) (tt LibInt.intR n)))
      = pw LibInt.intR (LibInt.intR.mul (LibLeg.leg m ((LibMod.znR (LibEulerCrit.k m)).neg (LibMod.znR (LibEulerCrit.k m)).one))
          (Int.ofNat (LibEulerCrit.k m + 1))) (n + 1) := by
  rw [← nP_mul n hn, LibGaussCyc.gauss_cyc n hn m hp hm, LibTraceGal.castZ_phi, LibTraceGal.castZ_phi,
    show (phiR n).mul (mono LibInt.intR n 0 _) (mono LibInt.intR n 0 _) = mono LibInt.intR n 0 _ from
      LibNormAdj.mono_mul LibInt.intR n (phig n) (phig_supp n) _ _, norm_const n hn hl]

end LibGaussStar

#print axioms LibGaussStar.mono_inj
#print axioms LibGaussStar.norm_const
#print axioms LibGaussStar.gauss_norm
