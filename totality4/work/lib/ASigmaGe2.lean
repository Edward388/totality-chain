/-
  lib/ASigmaGe2.lean — T46 shared library (for agent1/agent2 (divisor functions: two-term lower bound)):
    divs_split    divs (m+1) = divsUpTo (m+1) m ++ [m+1]
    dconv_ge2     f, g ≥ 0, n ≥ 2:  (f ⋆ g)(n) = f(1) g(n) + f(n) g(1) + R with R ≥ 0
    sigk_ge2      n ≥ 2:  σ_k(n) = 1 + n^k + R with R ≥ 0
    tau_ge2       n ≥ 2:  τ(n) = 2 + R with R ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaRec
import lib.DirBilin

namespace LibASigmaGe2
open DetChain LibInt LibSum LibARSPos LibADconvGe LibDivs LibVal LibMod

theorem divs_split (m : Nat) : divs (m + 1) = divsUpTo (m + 1) m ++ [m + 1] := by
  have hp : 0 < m + 1 := Nat.zero_lt_succ m
  have hz : (qr (m + 1) (m + 1)).2 = 0 := by
    rw [(qr_spec hp (m + 1)).2]; exact md_zero_of_dvd hp ⟨1, (Nat.mul_one _).symm⟩
  show divsUpTo (m + 1) m ++ cond (Nat.beq (qr (m + 1) (m + 1)).2 0) [m + 1] [] = _
  rw [hz]; rfl

theorem dconv_ge2 (f g : Nat → Int) (hf : ∀ x, NN (f x)) (hg : ∀ x, NN (g x)) (m : Nat) :
    ∃ R, NN R ∧ LibDirConv.dconv intR f g (m + 2) = f 1 * g (m + 2) + f (m + 2) * g 1 + R := by
  have hnn : ∀ x, NN ((fun t => intR.mul (f t) (g (LibDivSum.cof (m + 2) t))) x) := fun x =>
    LibASym2PosAll.nn_mul (hf x) (hg _)
  have h1 : 1 ∈ divsUpTo (m + 2) (m + 1) :=
    divsUpTo_of (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le m)) ⟨m + 2, (Nat.one_mul _).symm⟩
  obtain ⟨R, hR, e⟩ := nn_sum_ge _ hnn _ 1 h1
  refine ⟨R, hR, ?_⟩
  unfold LibDirConv.dconv
  rw [divs_split (m + 1), sum_append, e, LibASigmaSub.cof_one']
  show f 1 * g (m + 2) + R + (f (m + 2) * g (LibDivSum.cof (m + 2) (m + 2)) + 0) = _
  rw [LibDirBilin.cof_self (m + 1)]
  generalize f 1 * g (m + 2) = A; generalize f (m + 2) * g 1 = B; generalize R = C; lib_int

theorem sigk_ge2 (k m : Nat) :
    ∃ R, NN R ∧ LibDivFun.sig intR k (m + 2) = 1 + (((m + 2) ^ k : Nat) : Int) + R := by
  obtain ⟨R, hR, e⟩ := dconv_ge2 (LibDivFun.idk intR k) (LibDivFun.one1 intR) (LibASigmaGe.idk_nn k)
    LibASigmaGe.one_nn m
  refine ⟨R, hR, ?_⟩
  show LibDirConv.dconv intR (LibDivFun.idk intR k) (LibDivFun.one1 intR) (m + 2) = _
  rw [e]
  show LibRing.pw intR (LibRing.castN intR 1) k * 1 + LibRing.pw intR (LibRing.castN intR (m + 2)) k * 1 + R = _
  rw [LibCyclicFF.castN_int, LibCyclicFF.castN_int, LibDegBound.pw_intR, LibDegBound.pw_intR, Nat.one_pow]
  show (1 : Int) * 1 + Int.ofNat ((m + 2) ^ k) * 1 + R = 1 + Int.ofNat ((m + 2) ^ k) + R
  generalize Int.ofNat ((m + 2) ^ k) = X; generalize R = Y; lib_int

theorem tau_ge2 (m : Nat) : ∃ R, NN R ∧ LibARamGlobal.tau (m + 2) = 2 + R := by
  obtain ⟨R, hR, e⟩ := sigk_ge2 0 m
  refine ⟨R, hR, ?_⟩
  show LibDivFun.sig intR 0 (m + 2) = 2 + R
  rw [e]; show 1 + ((1 : Nat) : Int) + R = 2 + R; rfl

end LibASigmaGe2

#print axioms LibASigmaGe2.divs_split
#print axioms LibASigmaGe2.dconv_ge2
#print axioms LibASigmaGe2.sigk_ge2
#print axioms LibASigmaGe2.tau_ge2
