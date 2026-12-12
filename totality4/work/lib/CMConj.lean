/-
  lib/CMConj.lean — T46 shared library (G2264, for agent1 T48/T50): why the CM theta coefficients of lib/CMTheta7 and
  lib/CMThetaAll are real (integers): complex conjugation preserves the normalization.
  For α = u + vω in ℤ[ω], ω = (1 + √−d)/2 (ω̄ = 1 − ω), ᾱ = (u + v) − vω.  With h = (d + 1)/2 (ω ≡ h mod √−d):
    conj_res    (residue of ᾱ) − (residue of α) = d·(−v)            (so ᾱ ≡ α mod √−d: same normalization)
    conj_tr     tr ᾱ = tr α  (2(u + v) − v = 2u + v)
    conj_norm   N ᾱ = N α    (N = u² + uv + kv², k = (1 + d)/4)
  Hence the normalized elements of norm n come in conjugate pairs with the same trace, and Σ α = Σ ᾱ = ½ Σ tr α.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace LibCMConj

theorem conj_res {d h u v : Int} (hh : 2 * h = d + 1) : ((u + v) + h * (-v)) - (u + h * v) = d * (-v) := by
  have e : ((u + v) + h * (-v)) - (u + h * v) = v - (2 * h) * v := by lib_int
  rw [e, hh]; lib_int

theorem conj_tr (u v : Int) : 2 * (u + v) + (-v) = 2 * u + v := by lib_int

theorem conj_norm (k u v : Int) : (u + v) * (u + v) + (u + v) * (-v) + k * (-v) * (-v) = u * u + u * v + k * v * v := by
  lib_int

end LibCMConj

#print axioms LibCMConj.conj_res
#print axioms LibCMConj.conj_tr
#print axioms LibCMConj.conj_norm
