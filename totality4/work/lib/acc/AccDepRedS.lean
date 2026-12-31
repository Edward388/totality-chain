/-
  lib/acc/AccDepRedS.lean — T46 shared library, P vs NP cell 5' (round 1556, Q2d step 6: sym_of_comp). Every
  CompG (AccG M) circuit for W5-STCONN on n layers, M at least 2, gives for each of its 25 outputs a SYM of ANDs
  (acc_sym_modelD of LibAccSatD) on the 25 n edge bits: the output formula outF of form_of_comp has moduli at most M
  (mod_outF), depth at most 3 LibAccW5Split.len L + 1 (dp_outF) and size and fan-in at most LibAccDepRed8.NB M L 2 + 2 (sz_outF, fan_outF), so
  with the size parameter bS M n L = 25 n + 1 + M M + (M M + 1)(LibAccDepRed8.NB M L 2 + 3) all hypotheses of acc_sym_modelD hold.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed8
import lib.acc.AccSatD
namespace LibAccDepRedS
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

def bS (M n : Nat) (L : List (LibAccDepGen.Lay × Nat)) : Nat := 25 * n + 1 + M * M + (M * M + 1) * (LibAccDepRed8.NB M L 2 + 3)

theorem le_bS_n (M n : Nat) (L : List (LibAccDepGen.Lay × Nat)) : 25 * n + 1 ≤ bS M n L :=
  Nat.le_trans (Nat.le_add_right _ (M * M)) (Nat.le_add_right _ _)

theorem le_bS_M (M n : Nat) (L : List (LibAccDepGen.Lay × Nat)) : M * M ≤ bS M n L :=
  Nat.le_trans (Nat.le_add_left (M * M) (25 * n + 1)) (Nat.le_add_right _ _)

theorem le_bS_c (M n : Nat) (L : List (LibAccDepGen.Lay × Nat)) : (M * M + 1) * (LibAccDepRed8.NB M L 2 + 3) ≤ bS M n L :=
  Nat.le_add_left _ _

/-- **sym_of_comp**: a W5 circuit of AccG M gates is, output by output, a SYM of ANDs with the size and fan-in
  bounds of acc_sym_modelD. -/
theorem sym_of_comp (M : Nat) (hM : 2 ≤ M) (n D W : Nat) (hC : LibAccW5SplitG.CompG (LibAccW5SplitG.AccG M) n D W) :
    ∃ L : List (LibAccDepGen.Lay × Nat), LibAccW5Split.len L ≤ D ∧ ∀ c e, c < 5 → e < 5 →
      (∀ x : Nat → Bool, (∀ i, 25 * n ≤ i → x i = false) →
        LibAccW5Reach.rch x n c e = FM (25 * n) M (bS M n L) (LibAccDepRed4.outF M L (5 * c + e))
          (cntA x (LM (25 * n) M (bS M n L) (LibAccDepRed4.outF M L (5 * c + e))))) ∧
      FanL ((cC M M ((M * M + 1) * (3 * LibAccW5Split.len L + 1 + 1)) * depth (bS M n L)) ^ kKm ((M * M + 1) * (3 * LibAccW5Split.len L + 1 + 1)))
        (LM (25 * n) M (bS M n L) (LibAccDepRed4.outF M L (5 * c + e))) ∧
      lenL (LM (25 * n) M (bS M n L) (LibAccDepRed4.outF M L (5 * c + e))) <
        2 ^ ((cC M M ((M * M + 1) * (3 * LibAccW5Split.len L + 1 + 1)) * depth (bS M n L)) ^ kKm ((M * M + 1) * (3 * LibAccW5Split.len L + 1 + 1))) :=
  match hC with
  | ⟨L, hok, hlast, hlen, _, hg, hev⟩ => ⟨L, hlen, fun c e hc he => by
    have hM0 : 0 < M := Nat.le_trans (Nat.le_succ 1) hM
    have ho : 5 * c + e < LibAccW5Par.lastK (25 * n) L := by rw [hlast]; exact LibAccW5Reach.lt25 c e hc he
    have hNB := LibAccDepRed8.nd_outF M hM0 L (5 * c + e)
    have hc3 : LibAccDepRed8.NB M L 2 + 3 ≤ bS M n L :=
      Nat.le_trans (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _) (le_bS_c M n L)
    have hB : LibAccToLCShape.fanA (LibAccDepRed4.outF M L (5 * c + e)) ≤ bS M n L :=
      Nat.le_trans (LibAccDepRed8.fan_outF M hM0 L _) (Nat.le_trans (Nat.le_succ _) hc3)
    have hs1 : Found.Pnp815.szA (LibAccDepRed4.outF M L (5 * c + e)) + 1 ≤ LibAccDepRed8.NB M L 2 + 3 :=
      Nat.succ_le_succ (LibAccDepRed8.sz_outF M hM0 L _)
    have hsz : (M * M + 1) * (Found.Pnp815.szA (LibAccDepRed4.outF M L (5 * c + e)) + 1) ≤ 2 * bS M n L := by
      have e2 : 2 * bS M n L = bS M n L + bS M n L := by lib_nat
      rw [e2]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hs1) (Nat.le_trans (le_bS_c M n L) (Nat.le_add_right _ _))
    obtain ⟨hev2, hfan, hlen2⟩ := acc_sym_modelD (25 * n) M (3 * LibAccW5Split.len L + 1) (bS M n L)
      (LibAccDepRed4.outF M L (5 * c + e)) hM (LibAccDepRed5.mod_outF M L _) (LibAccDepRed6.dp_outF M L _) hB
      (le_bS_n M n L) (le_bS_M M n L) hsz
    refine ⟨fun x hx => ?_, hfan, hlen2⟩
    rw [← hev2 x hx]
    exact (LibAccDepRed4.out_form x M hM0 L (25 * n) hok hg (5 * c + e) ho _ (hev x c e hc he)).symm⟩

end LibAccDepRedS

#print axioms LibAccDepRedS.le_bS_n
#print axioms LibAccDepRedS.le_bS_M
#print axioms LibAccDepRedS.le_bS_c
#print axioms LibAccDepRedS.sym_of_comp
