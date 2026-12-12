/-
  lib/ASigmaGe.lean — T46 shared library (for agent1/agent2 (Eisenstein coefficients: lower bounds)):
    idk_nn       d^k ≥ 0
    sigk_ge      0 < n:  σ_k(n) = n^k + R with R ≥ 0        (the divisor d = n)
    sigk_ge_one  0 < n:  σ_k(n) = 1 + R with R ≥ 0          (the divisor d = 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaHecke

namespace LibASigmaGe
open DetChain LibInt LibARSPos LibADconvGe

theorem idk_nn (k d : Nat) : NN (LibDivFun.idk intR k d) :=
  ⟨d ^ k, by
    show LibRing.pw intR (LibRing.castN intR d) k = ((d ^ k : Nat) : Int)
    rw [LibCyclicFF.castN_int, LibDegBound.pw_intR]; rfl⟩

theorem one_nn (d : Nat) : NN (LibDivFun.one1 intR d) := ⟨1, rfl⟩

/-- **σ_k(n) ≥ n^k.** -/
theorem sigk_ge (k : Nat) {n : Nat} (hn : 0 < n) : ∃ R, NN R ∧ LibDivFun.sig intR k n = ((n ^ k : Nat) : Int) + R := by
  obtain ⟨R, hR, he⟩ := dconv_ge (LibDivFun.idk intR k) (LibDivFun.one1 intR) (idk_nn k) one_nn hn hn ⟨1, (Nat.mul_one n).symm⟩
  refine ⟨R, hR, ?_⟩
  show LibDirConv.dconv intR (LibDivFun.idk intR k) (LibDivFun.one1 intR) n = _
  rw [he]
  obtain ⟨N, hN⟩ := idk_nn k n
  have e : LibDivFun.idk intR k n = ((n ^ k : Nat) : Int) := by
    show LibRing.pw intR (LibRing.castN intR n) k = ((n ^ k : Nat) : Int)
    rw [LibCyclicFF.castN_int, LibDegBound.pw_intR]; rfl
  rw [e]
  show ((n ^ k : Nat) : Int) * 1 + R = _
  generalize ((n ^ k : Nat) : Int) = X; lib_int

/-- **σ_k(n) ≥ 1.** -/
theorem sigk_ge_one (k : Nat) {n : Nat} (hn : 0 < n) : ∃ R, NN R ∧ LibDivFun.sig intR k n = 1 + R := by
  obtain ⟨R, hR, he⟩ := dconv_ge_one (LibDivFun.idk intR k) (LibDivFun.one1 intR) (idk_nn k) one_nn hn
  refine ⟨R, hR, ?_⟩
  show LibDirConv.dconv intR (LibDivFun.idk intR k) (LibDivFun.one1 intR) n = _
  rw [he]
  show LibRing.pw intR (LibRing.castN intR 1) k * 1 + R = 1 + R
  rw [LibCyclicFF.castN_int, LibDegBound.pw_intR, Nat.one_pow]
  show (1 : Int) * 1 + R = 1 + R
  generalize R = X; lib_int

end LibASigmaGe

#print axioms LibASigmaGe.idk_nn
#print axioms LibASigmaGe.one_nn
#print axioms LibASigmaGe.sigk_ge
#print axioms LibASigmaGe.sigk_ge_one
