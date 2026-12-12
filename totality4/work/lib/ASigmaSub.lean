/-
  lib/ASigmaSub.lean — T46 shared library (for agent1/agent2 (divisor functions: submultiplicativity)):
    sig_nn        σ_k(n) ≥ 0
    sigk_sub      0 < m, 0 < n:  σ_k(m) σ_k(n) = σ_k(m n) + R with R ≥ 0      (σ_k(mn) ≤ σ_k(m) σ_k(n))
    tau_sub       τ(m n) ≤ τ(m) τ(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ATauHecke
import lib.ASym2PosAll

namespace LibASigmaSub
open DetChain LibInt LibARSPos LibADconvGe LibASigmaHecke

theorem sig_nn (k n : Nat) : NN (LibDivFun.sig intR k n) := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    obtain ⟨R, ⟨N, hN⟩, e⟩ := LibASigmaGe.sigk_ge_one k (Nat.succ_pos n)
    exact ⟨1 + N, by rw [e, hN]; rfl⟩

theorem cof_one' {n : Nat} : LibDivSum.cof n 1 = n :=
  (Nat.one_mul _).symm.trans (LibDivSum.cof_spec (Nat.lt_succ_self 0) ⟨n, (Nat.one_mul n).symm⟩)

/-- **σ_k(mn) ≤ σ_k(m) σ_k(n).** -/
theorem sigk_sub (k : Nat) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    ∃ R, NN R ∧ LibDivFun.sig intR k m * LibDivFun.sig intR k n = LibDivFun.sig intR k (m * n) + R := by
  rw [sigk_hecke k hm hn]
  have hg : 0 < LibFastGcd.fgcd m n := LibFastGcd.fgcd_pos hn
  have h1 : 1 ∈ LibDivs.divs (LibFastGcd.fgcd m n) := LibDivs.divs_of hg (Nat.le_refl 1) ⟨_, (Nat.one_mul _).symm⟩
  obtain ⟨R, hR, e⟩ := nn_sum_ge (fun d => ck k d * LibDivFun.sig intR k (LibDivSum.cof m d * LibDivSum.cof n d))
    (fun d => LibASym2PosAll.nn_mul ⟨d ^ k, rfl⟩ (sig_nn k _)) _ 1 h1
  refine ⟨R, hR, ?_⟩
  rw [e]
  show ck k 1 * LibDivFun.sig intR k (LibDivSum.cof m 1 * LibDivSum.cof n 1) + R = _
  rw [cof_one', cof_one', ck_one]
  generalize LibDivFun.sig intR k (m * n) = X; lib_int

theorem tau_sub {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    ∃ R, NN R ∧ LibARamGlobal.tau m * LibARamGlobal.tau n = LibARamGlobal.tau (m * n) + R :=
  sigk_sub 0 hm hn

end LibASigmaSub

#print axioms LibASigmaSub.sig_nn
#print axioms LibASigmaSub.cof_one'
#print axioms LibASigmaSub.sigk_sub
#print axioms LibASigmaSub.tau_sub
