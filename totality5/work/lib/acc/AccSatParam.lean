/-
  lib/acc/AccSatParam.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2): the parameters of the
  table decision with B chosen. With S = szA f + lvA f + fanA f + n' + 2 and B = (M·M + 1) · 2^k · S, every size
  hypothesis of sat_table holds, depth B ≤ depth (M·M + 1) + (k + 1) + depth S, and so (sat_param)
      |L| < 2^(A^Km),  A = cC M M g · (depth (M·M + 1) + k + 1 + depth S),  g = (M·M + 1)(d + 3),
  so A is C · (k + log s) with C depending only on M and d. If A^Km ≤ n' the table work
  |L| · n' + n' · 2^n' + 2^n' is at most (2n' + 1) · 2^n' (work_le), against 2^(k + n') for trying every point.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatTable

namespace LibAccSatParam
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField
  LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer
  LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable

theorem one_le_two_pow (k : Nat) : 1 ≤ 2 ^ k := LibAccClosedArith.one_le_pow (by decide : 1 ≤ 2) k

theorem depth_two_pow (k : Nat) : depth (2 ^ k) ≤ k + 1 := by
  refine LibAccClosedArith.depth_min ?_
  show 2 ^ k + 1 ≤ 2 ^ k * 2
  have h := one_le_two_pow k
  generalize 2 ^ k = q at h
  exact Nat.le_trans (Nat.add_le_add_left h q) (Nat.le_of_eq (by lib_nat))

/-- **The table decision with B chosen.** -/
theorem sat_param (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    ∃ L : List (List Nat), ∃ F : Nat → Bool,
      lenL L < 2 ^ ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) ∧
      LibAccZetaTree.AllVarsLt n' L ∧
      ((∃ x : Nat → Bool, (∀ i, k + n' ≤ i → x i = false) ∧ evA x f = true) ↔
        anyF F (LibAccZetaTree.zeta (LibAccZetaTree.insL L n')) = true) := by
  generalize hS : szA f + lvA f + fanA f + n' + 2 = S
  have hS1 : 1 ≤ S := by rw [← hS]; exact Nat.le_add_left 1 _
  have hM1 : 1 ≤ M * M + 1 := Nat.le_add_left 1 _
  have hP := one_le_two_pow k
  have hB1 : S ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul S).symm) (Nat.mul_le_mul_right S (Nat.mul_le_mul hM1 hP))
  have hfan : fanA f ≤ (M * M + 1) * 2 ^ k * S := by
    refine Nat.le_trans ?_ hB1; rw [← hS]
    exact Nat.le_trans (Nat.le_add_left _ (szA f + lvA f)) (Nat.le_trans (Nat.le_add_right _ n') (Nat.le_add_right _ 2))
  have h2k : 2 ^ k ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hM1))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hS1))
  have hn : n' + 1 ≤ (M * M + 1) * 2 ^ k * S := by
    refine Nat.le_trans ?_ hB1; rw [← hS]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left n' _) 1) (Nat.add_le_add_left (by decide : 1 ≤ 2) _)
  have hMB : M * M ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hP))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hS1)))
  have hsz : (M * M + 1) * (2 ^ k * (szA f + lvA f) + 2) ≤ 2 * ((M * M + 1) * 2 ^ k * S) := by
    have e1 : 2 ^ k * (szA f + lvA f) + 2 ≤ 2 * (2 ^ k * S) := by
      rw [← hS]
      generalize 2 ^ k = q at hP
      generalize szA f + lvA f = a
      have : q * a + 2 ≤ q * a + q * 2 := Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul 2).symm) (Nat.mul_le_mul_right 2 hP)) _
      refine Nat.le_trans this ?_
      have e2 : q * a + q * 2 ≤ q * (a + fanA f + n' + 2) := by
        refine Nat.le_trans (Nat.le_of_eq (by lib_nat : q * a + q * 2 = q * (a + 2))) (Nat.mul_le_mul_left q ?_)
        exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right a (fanA f)) (Nat.le_add_right _ n')) 2
      refine Nat.le_trans e2 ?_
      generalize q * (a + fanA f + n' + 2) = y
      exact Nat.le_trans (Nat.le_add_left y y) (Nat.le_of_eq (by lib_nat))
    exact Nat.le_trans (Nat.mul_le_mul_left _ e1) (Nat.le_of_eq (by lib_nat))
  obtain ⟨L, F, hlen, hv, hiff⟩ := sat_table n' k M d ((M * M + 1) * 2 ^ k * S) f hM hmod hd hfan h2k hn hMB hsz
  have hdB : depth ((M * M + 1) * 2 ^ k * S) ≤ depth (M * M + 1) + (k + 1) + depth S :=
    Nat.le_trans (LibAccClosedBound.depth_mul _ _)
      (Nat.add_le_add_right (Nat.le_trans (LibAccClosedBound.depth_mul _ _) (Nat.add_le_add_left (depth_two_pow k) _)) _)
  refine ⟨L, F, Nat.lt_of_lt_of_le hlen (LibAccClosedArith.pw_le_r (Nat.le_succ 1)
    (LibAccFqLayer.pow_le (Nat.mul_le_mul_left _ hdB) _)), hv, hiff⟩

/-- **The table work.** -/
theorem work_le (n' N : Nat) (h : N ≤ 2 ^ n') : N * n' + n' * 2 ^ n' + 2 ^ n' ≤ (2 * n' + 1) * 2 ^ n' := by
  have h1 : N * n' ≤ n' * 2 ^ n' := Nat.le_trans (Nat.mul_le_mul_right n' h) (Nat.le_of_eq (Nat.mul_comm _ _))
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) (Nat.le_of_eq ?_)
  generalize 2 ^ n' = q; lib_nat

end LibAccSatParam

#print axioms LibAccSatParam.one_le_two_pow
#print axioms LibAccSatParam.depth_two_pow
#print axioms LibAccSatParam.sat_param
#print axioms LibAccSatParam.work_le
