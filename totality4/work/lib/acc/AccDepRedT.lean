/-
  lib/acc/AccDepRedT.lean — T46 shared library, P vs NP cell 5' (round 1558, Q2d step 6b: sym_of_compW). The node
  bound of AccDepRed9 is polynomial for fixed depth: one layer maps B to at most (PW M W + 1) B with
  PW M W = 2 M (2 M + 7) (W + 1) (stepW_le), so NBW M W D 2 is at most 2 (PW M W + 1)^D (nbw_le). Hence every
  CompG (AccG M) circuit for W5-STCONN on n layers with depth D and W wires is, output by output, a SYM of ANDs
  (acc_sym_modelD) whose size parameter bW M n W D = 25 n + 1 + M M + (M M + 1)(2 (PW M W + 1)^D + 3) and formula
  depth 3 D + 1 depend only on n, M, W and D (sym_of_compW).
  Reuses pow_mono (AccNechCount). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed9
namespace LibAccDepRedT
set_option autoImplicit false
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam
open LibAccSatD

def PW (M W : Nat) : Nat := 2 * M * (2 * M + 7) * (W + 1)

theorem stepW_le (M W B : Nat) (hB : 1 ≤ B) : LibAccDepRed9.stepW M W B ≤ (PW M W + 1) * B := by
  have hWB : 1 ≤ (W + 1) * B := Nat.mul_le_mul (Nat.le_add_left 1 W) hB
  have h1 : W * B ≤ (W + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ W)
  have hX : LibAccDepRed8.cB M (W * B) + 1 ≤ (2 * M + 7) * ((W + 1) * B) := by
    have e : (2 * M + 7) * ((W + 1) * B) = M * ((W + 1) * B) + (W + 1) * B + (M + 6) * ((W + 1) * B) := by lib_nat
    rw [e]
    show M * (W * B) + W * B + M + 5 + 1 ≤ _
    have h3 : M + 6 ≤ (M + 6) * ((W + 1) * B) := by
      have := Nat.mul_le_mul_left (M + 6) hWB
      rw [Nat.mul_one] at this
      exact this
    have e2 : M * (W * B) + W * B + M + 5 + 1 = M * (W * B) + W * B + (M + 6) := by lib_nat
    rw [e2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left M h1) h1) h3
  show M * (2 * (LibAccDepRed8.cB M (W * B) + 1)) ≤ (PW M W + 1) * B
  have e3 : M * (2 * ((2 * M + 7) * ((W + 1) * B))) = PW M W * B := by unfold PW; lib_nat
  exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 hX)) (Nat.le_of_eq e3))
    (Nat.mul_le_mul_right B (Nat.le_succ _))

theorem stepW_pos (M W B : Nat) (hM : 1 ≤ M) : 1 ≤ LibAccDepRed9.stepW M W B :=
  Nat.mul_le_mul hM (Nat.mul_le_mul (Nat.le_succ 1) (Nat.le_add_left 1 _))

theorem nbw_le (M W : Nat) (hM : 1 ≤ M) : ∀ k B, 1 ≤ B → LibAccDepRed9.NBW M W k B ≤ (PW M W + 1) ^ k * B
  | 0, B, _ => by show B ≤ 1 * B; rw [Nat.one_mul]; exact Nat.le_refl B
  | k + 1, B, hB => by
    show LibAccDepRed9.NBW M W k (LibAccDepRed9.stepW M W B) ≤ (PW M W + 1) ^ (k + 1) * B
    have e : (PW M W + 1) ^ (k + 1) * B = (PW M W + 1) ^ k * ((PW M W + 1) * B) := by
      rw [Nat.pow_succ]; lib_nat
    rw [e]
    exact Nat.le_trans (nbw_le M W hM k _ (stepW_pos M W B hM)) (Nat.mul_le_mul_left _ (stepW_le M W B hB))

def bW (M n W D : Nat) : Nat := 25 * n + 1 + M * M + (M * M + 1) * ((PW M W + 1) ^ D * 2 + 3)

/-- **sym_of_compW**: a W5 circuit of AccG M gates with depth D and W wires is, output by output, a SYM of ANDs whose
  size parameter and depth depend only on n, M, W, D. -/
theorem sym_of_compW (M : Nat) (hM : 2 ≤ M) (n D W : Nat) (hC : LibAccW5SplitG.CompG (LibAccW5SplitG.AccG M) n D W) :
    ∃ L : List (LibAccDepGen.Lay × Nat), ∀ c e, c < 5 → e < 5 →
      (∀ x : Nat → Bool, (∀ i, 25 * n ≤ i → x i = false) →
        LibAccW5Reach.rch x n c e = FM (25 * n) M (bW M n W D) (LibAccDepRed4.outF M L (5 * c + e))
          (cntA x (LM (25 * n) M (bW M n W D) (LibAccDepRed4.outF M L (5 * c + e))))) ∧
      FanL ((cC M M ((M * M + 1) * (3 * D + 1 + 1)) * depth (bW M n W D)) ^ kKm ((M * M + 1) * (3 * D + 1 + 1)))
        (LM (25 * n) M (bW M n W D) (LibAccDepRed4.outF M L (5 * c + e))) ∧
      lenL (LM (25 * n) M (bW M n W D) (LibAccDepRed4.outF M L (5 * c + e))) <
        2 ^ ((cC M M ((M * M + 1) * (3 * D + 1 + 1)) * depth (bW M n W D)) ^ kKm ((M * M + 1) * (3 * D + 1 + 1))) :=
  match hC with
  | ⟨L, hok, hlast, hlen, hW, hg, hev⟩ => ⟨L, fun c e hc he => by
    have hM0 : 0 < M := Nat.le_trans (Nat.le_succ 1) hM
    have hM1 : 1 ≤ M := hM0
    have ho : 5 * c + e < LibAccW5Par.lastK (25 * n) L := by rw [hlast]; exact LibAccW5Reach.lt25 c e hc he
    have hN := LibAccDepRed9.nd_outFW M hM0 W L (25 * n) hok hW (5 * c + e) ho
    have hP : LibAccDepRed9.NBW M W (LibAccW5Split.len L) 2 ≤ (PW M W + 1) ^ D * 2 :=
      Nat.le_trans (nbw_le M W hM1 _ 2 (Nat.le_succ 1)) (Nat.mul_le_mul_right 2 (by
        obtain ⟨k, hk⟩ := Nat.le.dest hlen
        rw [← hk]
        exact LibAccNechCount.pow_mono (PW M W) _ k))
    have hc3 : (PW M W + 1) ^ D * 2 + 3 ≤ bW M n W D :=
      Nat.le_trans (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _) (Nat.le_add_left _ (25 * n + 1 + M * M))
    have hnd : LibAccNechCount.ndA (LibAccDepRed4.outF M L (5 * c + e)) + 1 ≤ (PW M W + 1) ^ D * 2 + 3 :=
      Nat.succ_le_succ (Nat.le_trans hN (Nat.add_le_add_right hP 2))
    have hB : LibAccToLCShape.fanA (LibAccDepRed4.outF M L (5 * c + e)) ≤ bW M n W D :=
      Nat.le_trans (LibAccDepRed7.fan_le _) (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hnd hc3))
    have hsz : (M * M + 1) * (Found.Pnp815.szA (LibAccDepRed4.outF M L (5 * c + e)) + 1) ≤ 2 * bW M n W D := by
      have e2 : 2 * bW M n W D = bW M n W D + bW M n W D := by lib_nat
      rw [e2]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.succ_le_succ (LibAccDepRed7.sz_le _)) hnd))
        (Nat.le_trans (Nat.le_add_left _ (25 * n + 1 + M * M)) (Nat.le_add_right _ _))
    have hdp : Found.Pnp815.dpA (LibAccDepRed4.outF M L (5 * c + e)) ≤ 3 * D + 1 :=
      Nat.le_trans (LibAccDepRed6.dp_outF M L _) (Nat.succ_le_succ (Nat.mul_le_mul_left 3 hlen))
    have hn1 : 25 * n + 1 ≤ bW M n W D := Nat.le_trans (Nat.le_add_right _ (M * M)) (Nat.le_add_right _ _)
    have hMM : M * M ≤ bW M n W D := Nat.le_trans (Nat.le_add_left (M * M) (25 * n + 1)) (Nat.le_add_right _ _)
    obtain ⟨hev2, hfan, hlen2⟩ := acc_sym_modelD (25 * n) M (3 * D + 1) (bW M n W D)
      (LibAccDepRed4.outF M L (5 * c + e)) hM (LibAccDepRed5.mod_outF M L _) hdp hB hn1 hMM hsz
    refine ⟨fun x hx => ?_, hfan, hlen2⟩
    rw [← hev2 x hx]
    exact (LibAccDepRed4.out_form x M hM0 L (25 * n) hok hg (5 * c + e) ho _ (hev x c e hc he)).symm⟩

end LibAccDepRedT

#print axioms LibAccDepRedT.stepW_le
#print axioms LibAccDepRedT.stepW_pos
#print axioms LibAccDepRedT.nbw_le
#print axioms LibAccDepRedT.sym_of_compW
