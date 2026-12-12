/-
  lib/AFusionSigmaK.lean — T46 shared library (for agent1/agent2 (σ_k as Hecke eigenvalues of Eisenstein series)):
    sigk_geo      σ_k(p^e) = 1 + p^k + … + (p^k)^e        (library σ_k = id^k ⋆ 1, p prime)
    sigk_fusion   σ_k(p^a) σ_k(p^(a+r)) = Σ_c wt(p^k; a, r, c) σ_k(p^c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionSigma
import lib.DegBound
import lib.ARamGen

namespace LibAFusionSigmaK
open LibInt LibAVPoly LibASU2Exp LibAFusion LibAFusionCount LibAFusionSigma

theorem sigk_geo {p : Nat} (hp : LibPrimePow.Prime p) (k e : Nat) :
    LibDivFun.sig intR k (p ^ e) = geo ((p ^ k : Nat) : Int) e := by
  rw [LibDivFun.sig_pp intR hp k e]
  rw [LibNewton.cv_ext intR e _ (fun j => (((p ^ k) ^ j : Nat) : Int)) (fun _ => intR.one) (fun _ => 1) (fun j => by
    show LibRing.pw intR (LibRing.castN intR (p ^ j)) k = (((p ^ k) ^ j : Nat) : Int)
    rw [LibCyclicFF.castN_int, LibDegBound.pw_intR, LibARamGen.pow_comm' p k j]; rfl) (fun _ => rfl)]
  exact cv_geo (p ^ k) e

/-- **Hecke relation for σ_k at prime powers.** -/
theorem sigk_fusion {p : Nat} (hp : LibPrimePow.Prime p) (k a r : Nat) :
    LibDivFun.sig intR k (p ^ a) * LibDivFun.sig intR k (p ^ (a + r)) =
      sr (fun c => wt ((p ^ k : Nat) : Int) a r c * LibDivFun.sig intR k (p ^ c)) (r + 2 * a + 1) := by
  rw [sigk_geo hp, sigk_geo hp, LibASU2Exp.sr_congr _ _ (fun c => by rw [sigk_geo hp]) _]
  exact fusion_sigma _ a r

end LibAFusionSigmaK

#print axioms LibAFusionSigmaK.sigk_geo
#print axioms LibAFusionSigmaK.sigk_fusion
