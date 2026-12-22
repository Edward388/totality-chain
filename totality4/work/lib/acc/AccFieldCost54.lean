/-
  lib/acc/AccFieldCost54.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F54: the savings bound of
  the Williams scheme for the actual counted table list satLC with a polynomial P, all three counted parts explicit.
  With the product list PFs, gate list Gs and bounds Bds of the table (named below),
      k + depth (szA f + (k+2)·lvA f) + 1 ≤ a                       (OR-rest part, orRest_bits)
      (LFC …).2 ≤ 2^a                                               (LF build, from LFC_bits / lf_bits)
      (Kq + 1)·(lenS PFs · nF Gs Bds 1 (lenS PFs))·(dF Gs Bds 1 (lenS PFs) + 1) ≤ 2^a   (cells, cells_LFC)
      a + 2 ≤ n'
  give satCost n' k M f (satLC n' k M f).2 cc ≤ 2^n'·(2n' + 3 + 2(1 + Pc)) for cc ≤ Pc               (sat_save_final)
  and with the stored SYM call (AccFieldCost17) Pc = |Gl| + 2.
    sat_save_final
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost53

namespace LibAccFieldCost54
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable
  LibAccFieldCost26 LibAccFieldCost41 LibAccFieldCost42 LibAccFieldCost46 LibAccFieldCost48 LibAccFieldCost50
  LibAccFieldCost37 LibAccFieldCost53 LibAccSatCostB19 LibAccSymClosedMD LibAccToLCGL LibAccTimedSlots LibAccToLC
  LibAccPrimeList LibAccMajFinal LibAccSatCostB23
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

/-- the product list of the table. -/
def PFs (n' k M : Nat) (f : AF) : List (List (List (List Nat))) :=
  PF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f) (LmOf (psUp facF M).length (dpA (gOf n' k f))) (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))

/-- the gate list of the table. -/
def Gs (n' k M : Nat) (f : AF) : GL :=
  glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f)) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))) ((LmOf (psUp facF M).length (dpA (gOf n' k f))) + 1)

/-- the bounds of the table. -/
def Bds (n' k M : Nat) (f : AF) : List (Nat × Nat) := bdOf (maxEF facF (gOf n' k f)) (Gs n' k M f)

/-- the stored top count of the table. -/
def Kq (n' k M : Nat) (f : AF) : Nat :=
  lastD (sqNat (kAt (psUp facF M).length (psUp facF M) 1 ((LmOf (psUp facF M).length (dpA (gOf n' k f))) + 1) + 1) (depth2 (lenS (PFs n' k M f))))
    (msOf (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f)) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))) (LmOf (psUp facF M).length (dpA (gOf n' k f))))
      (tlB (Bds n' k M f)) (1 * (3 ^ depth2 (lenS (PFs n' k M f)) * (hdB (Bds n' k M f)).1))
      (lenS (PFs n' k M f) * aN (depth2 (lenS (PFs n' k M f))) (hdB (Bds n' k M f)).2 ^ 1)) - 1

/-- **The savings bound for the actual table, all parts explicit.** -/
theorem sat_save_final (n' k M d a : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (h1 : k + depth (szA f + (k + 2) * lvA f) + 1 ≤ a)
    (h2 : (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f) (LmOf (psUp facF M).length (dpA (gOf n' k f))) (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).2 ≤ 2 ^ a)
    (hB : AllP (fun σ => BdOK (layT (Gs n' k M f) σ) (Bds n' k M f)) (PFs n' k M f))
    (hn : norm (varI (compF (psUp facF M).length (psUp facF M) facF (gOf n' k f) (n' + 1)).2.1) ≤ lenS (PFs n' k M f))
    (h3 : (Kq n' k M f + 1) * (lenS (PFs n' k M f) * nF (Gs n' k M f) (Bds n' k M f) 1 (lenS (PFs n' k M f))) *
        (dF (Gs n' k M f) (Bds n' k M f) 1 (lenS (PFs n' k M f)) + 1) ≤ 2 ^ a)
    (ha : a + 2 ≤ n') (cc Pc : Nat) (hcc : cc ≤ Pc) :
    satCost n' k M f (satLC n' k M f).2 cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * (1 + Pc)) :=
  sat_save_LC n' k M d a f hM hmod hd hA (b_mono (orRest_bits k _) h1) h2
    (Nat.le_trans (cells_LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f) (LmOf (psUp facF M).length (dpA (gOf n' k f))) (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f))))) hB hn) h3) ha cc Pc hcc

end LibAccFieldCost54

#print axioms LibAccFieldCost54.sat_save_final
