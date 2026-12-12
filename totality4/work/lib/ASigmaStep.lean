/-
  lib/ASigmaStep.lean — T46 shared library (for agent1/agent2 (divisor functions at prime powers)):
    sigk_step    p prime:  σ_k(p^(e+1)) = 1 + p^k σ_k(p^e)
    sigk_cong    p prime:  σ_k(p^e) = 1 + p^k X for some X ≥ 0 (e ≥ 1), so σ_k(p^e) ≡ 1 (mod p^k)
    sigk_dvd_p   p prime:  σ_(k+1)(p^e) = 1 + p · Y, so p does not divide it
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APerfectSmall

namespace LibASigmaStep
open DetChain LibInt LibARSPos LibAFusionCount LibAFusionSigmaK

theorem sigk_step {p : Nat} (hp : LibPrimePow.Prime p) (k e : Nat) :
    LibDivFun.sig intR k (p ^ (e + 1)) = 1 + ((p ^ k : Nat) : Int) * LibDivFun.sig intR k (p ^ e) := by
  rw [sigk_geo hp, sigk_geo hp]; rfl

theorem sigk_cong {p : Nat} (hp : LibPrimePow.Prime p) (k e : Nat) :
    ∃ X, NN X ∧ LibDivFun.sig intR k (p ^ (e + 1)) = 1 + ((p ^ k : Nat) : Int) * X :=
  ⟨LibDivFun.sig intR k (p ^ e), LibASigmaSub.sig_nn k _, sigk_step hp k e⟩

theorem sigk_dvd_p {p : Nat} (hp : LibPrimePow.Prime p) (k e : Nat) :
    ∃ Y, NN Y ∧ LibDivFun.sig intR (k + 1) (p ^ e) = 1 + (p : Int) * Y := by
  cases e with
  | zero =>
    refine ⟨0, ⟨0, rfl⟩, ?_⟩
    rw [sigk_geo hp]; show (1 : Int) = 1 + (p : Int) * 0; generalize (p : Int) = P; lib_int
  | succ e =>
    obtain ⟨X, ⟨N, hN⟩, h⟩ := sigk_cong hp (k + 1) e
    refine ⟨((p ^ k : Nat) : Int) * X, LibASym2PosAll.nn_mul ⟨p ^ k, rfl⟩ ⟨N, hN⟩, ?_⟩
    rw [h]
    show 1 + ((p ^ k : Nat) : Int) * (p : Int) * X = _
    generalize ((p ^ k : Nat) : Int) = A; generalize (p : Int) = P; generalize X = Z; lib_int

end LibASigmaStep

#print axioms LibASigmaStep.sigk_step
#print axioms LibASigmaStep.sigk_cong
#print axioms LibASigmaStep.sigk_dvd_p
