/-
  lib/AAbundant.lean — T46 shared library (for agent1/agent2 (divisor sums: an abundant family)):
    abundant_2a3   σ(2^(a+2)·3) = 2·(2^(a+2)·3) + 1 + R with R ≥ 0      (12, 24, 48, … are abundant)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ADeficient
import lib.PrimeBridge

namespace LibAAbundant
open DetChain LibInt LibARSPos LibADconvGe LibAFusionCount

theorem p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem abundant_2a3 (a : Nat) : ∃ R, NN R ∧
    LibDivFun.sig intR 1 (2 ^ (a + 2) * 3) = 2 * ((2 ^ (a + 2) * 3 : Nat) : Int) + 1 + R := by
  have h2 : ¬ 2 ∣ 3 := fun ⟨c, hc⟩ => LibAPerfect.odd_ne_even 1 c hc
  have hc := LibPrimePow.cop_pow LibMultUnique.prime2 h2 (a + 2)
  rw [LibASigmaHecke.sig_mul_cop 1 (LibMobiusPow.pw_pos (Nat.zero_lt_succ 1) _) (by decide) hc,
    LibAFusionSigmaK.sigk_geo LibMultUnique.prime2, LibASigmaRec.sigk_p p3]
  have hg := LibAPerfect.geo2 (a + 2)
  obtain ⟨T, hT⟩ := Nat.le.dest (LibMobiusPow.pw_pos (Nat.zero_lt_succ 1) a)
  refine ⟨8 * (T : Int) + 3, nn_add (LibASym2PosAll.nn_mul ⟨8, rfl⟩ ⟨T, rfl⟩) ⟨3, rfl⟩, ?_⟩
  have e1 : ((2 ^ (a + 2 + 1) : Nat) : Int) = 8 * (((2 ^ a) : Nat) : Int) := by
    show (((2 ^ a * 2 * 2 * 2) : Nat) : Int) = _
    show (((2 ^ a : Nat) : Int) * 2 * 2 * 2) = _
    generalize (((2 ^ a) : Nat) : Int) = X; lib_int
  have e2 : ((2 ^ (a + 2) * 3 : Nat) : Int) = 12 * (((2 ^ a) : Nat) : Int) := by
    show (((2 ^ a : Nat) : Int) * 2 * 2 * 3) = _
    generalize (((2 ^ a) : Nat) : Int) = X; lib_int
  have e3 : (((2 ^ a) : Nat) : Int) = (T : Int) + 1 := by
    rw [← hT]; show ((Nat.succ 0 + T : Nat) : Int) = _; rw [Nat.add_comm]; rfl
  rw [e1, e3] at hg
  rw [e2, e3]
  have hG : geo ((2 ^ 1 : Nat) : Int) (a + 2) = 8 * ((T : Int) + 1) - 1 := by
    generalize geo ((2 ^ 1 : Nat) : Int) (a + 2) = G at hg ⊢
    have : G = G + 1 - 1 := by lib_int
    rw [this, hg]
  rw [hG]
  show (8 * ((T : Int) + 1) - 1) * (1 + ((3 ^ 1 : Nat) : Int) * 1) = 2 * (12 * ((T : Int) + 1)) + 1 + (8 * (T : Int) + 3)
  show (8 * ((T : Int) + 1) - 1) * (1 + 3 * 1) = 2 * (12 * ((T : Int) + 1)) + 1 + (8 * (T : Int) + 3)
  generalize (T : Int) = X; lib_int

end LibAAbundant

#print axioms LibAAbundant.p3
#print axioms LibAAbundant.abundant_2a3
