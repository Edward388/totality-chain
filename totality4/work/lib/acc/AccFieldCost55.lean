/-
  lib/acc/AccFieldCost55.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F55: the pruning cells of
  the actual LF table straight from the closed table theorem acc_sym_closed_mF (AccSymClosedMD): every row has at most
  Q = (cC K E ((R+1)d)·depth B)^kKm((R+1)d) variables and there are fewer than 2^Q rows, so
      cellsP (LFC …).1 ≤ 2^Q·(Q + 1) ≤ 2^(Q + depth (Q + 1))                                       (cells_LF_closed)
  under the hypotheses of acc_sym_closed_mF only (no separate BdOK / norm conditions). This is the third part of
  sat_save_LC (AccFieldCost46) in closed form.
    rows_of_fan, cells_LF_closed
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost54

namespace LibAccFieldCost55
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable
  LibAccFieldCost42 LibAccFieldCost48 LibAccSatCostB19 LibAccSymClosedMD LibAccToLCGL LibAccTimedSlots LibAccToLC
  LibAccPrimeList LibAccMajFinal LibAccSatCostB23 LibAccShortSize LibAccPolAnd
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccZetaTree LibAccSatTable LibAccTableCost LibAccSatD LibAccSatParam LibAccSatTotal LibAccSatCostT LibAccSatQP
  LibAccSatSave

theorem rows_of_fan (D : Nat) : ∀ L : List (List Nat), FanL D L → RowsLe D L
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ => ⟨h1, rows_of_fan D L h2⟩

/-- **The pruning cells of the actual table in closed form.** -/
theorem cells_LF_closed (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B d E : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : (R + 1) * szA f ≤ 2 * B)
    (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) (Lm e : Nat) (hL : (R + 1) * dpA f = Lm + 1) (he : e + 1 = depth (4 * B))
    (Fs : Nat → List (List (List Nat)))
    (hFs : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B (tF n R ps fac f Lm) (Fs q) q) :
    cellsP (LFC n R ps fac f kd B Lm Fs).1 ≤ 2 ^ (((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) + depth (((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) + 1)) := by
  have hm := acc_sym_closed_mF n R ps fac f kd K B d E hR hv hcf hkd hps hKd hKp hB hRB hB1 hn hsz hd hE Lm e hL he Fs hFs
  rw [LFC_val]
  have h1 := cellsP_le _ _ (rows_of_fan _ _ hm.2.1)
  rw [← LibAccSatTotal.lenL_eq] at h1
  exact Nat.le_trans h1 (b_mul (Nat.le_of_lt hm.2.2) (b_depth _))

end LibAccFieldCost55

#print axioms LibAccFieldCost55.rows_of_fan
#print axioms LibAccFieldCost55.cells_LF_closed
