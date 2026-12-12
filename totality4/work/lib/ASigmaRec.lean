/-
  lib/ASigmaRec.lean — T46 shared library (for agent1/agent2 (Eisenstein Hecke eigenvalues: local recurrence)):
    sigk_rec   p prime:  σ_k(p^(a+2)) + p^k σ_k(p^a) = σ_k(p) σ_k(p^(a+1))
    sigk_sq    p prime:  σ_k(p)² = σ_k(p²) + p^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaMono

namespace LibASigmaRec
open DetChain LibInt LibAFusionCount LibAFusionSigmaK

theorem sigk_p {p : Nat} (hp : LibPrimePow.Prime p) (k : Nat) :
    LibDivFun.sig intR k p = 1 + ((p ^ k : Nat) : Int) * 1 := by
  have h := sigk_geo hp k 1; rw [LibASym2Prime.pow_one'] at h; rw [h]; rfl

theorem sigk_rec {p : Nat} (hp : LibPrimePow.Prime p) (k a : Nat) :
    LibDivFun.sig intR k (p ^ (a + 2)) + ((p ^ k : Nat) : Int) * LibDivFun.sig intR k (p ^ a) =
      LibDivFun.sig intR k p * LibDivFun.sig intR k (p ^ (a + 1)) := by
  rw [sigk_geo hp, sigk_geo hp, sigk_geo hp, sigk_p hp]
  exact LibASigmaHecke.geo_rec _ a

theorem sigk_sq {p : Nat} (hp : LibPrimePow.Prime p) (k : Nat) :
    LibDivFun.sig intR k p * LibDivFun.sig intR k p = LibDivFun.sig intR k (p ^ 2) + ((p ^ k : Nat) : Int) := by
  rw [sigk_geo hp, sigk_p hp]
  show (1 + ((p ^ k : Nat) : Int) * 1) * (1 + ((p ^ k : Nat) : Int) * 1) =
    1 + ((p ^ k : Nat) : Int) * (1 + ((p ^ k : Nat) : Int) * 1) + ((p ^ k : Nat) : Int)
  generalize ((p ^ k : Nat) : Int) = P; lib_int

end LibASigmaRec

#print axioms LibASigmaRec.sigk_p
#print axioms LibASigmaRec.sigk_rec
#print axioms LibASigmaRec.sigk_sq
