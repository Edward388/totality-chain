/-
  T330 piece 2944. found/Pnp2944 -- cell 3, step C3-7 (c1): the modulus bound of the decider from window 4's
  constants. With g = wrapA (tr n' (orRest k f)), R = |psUp facF M| and B = satB n' k M f, the fold's layer list gS,
  bound list bS and seed count sS = satS (Pnp2937) are window 4's Gl, Bd and S (LibAccSatConsts.sat_consts, Kamiak
  checked). Every nest modulus of satMs is at most Bsat = sqNat (M + 1) (depth2 Nn) with Nn the fold's second count
  (sat_ms_le, by Pnp2938.ms_le_all), and sS >= 1 (sat_s_pos). These are the hypotheses hBB and hS of ParOK
  (Pnp2940) up to the width; the width bound comes from LibAccSatConsts.model_depth in the next piece.
    * gS, bS, sS, nS, Bsat, sat_ms_le, sat_s_pos.
  CIC dependence: none.
-/
import found.Pnp2937
import found.Pnp2938
import lib.acc.AccSatConsts
namespace Found.Pnp2944
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD LibAccSatConsts

/-- the fold's layer list. -/
def gS (n' k M : Nat) (f : AF) : GL :=
  glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length
    (psUp facF M) 1 (satB n' k M f)
    (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))
      (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))
    (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1)

/-- the fold's bound list. -/
def bS (n' k M : Nat) (f : AF) : List (Nat × Nat) := bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (gS n' k M f)

/-- the seed count. -/
def sS (n' k M : Nat) (f : AF) : Nat := Found.Pnp2937.satS n' k M (satB n' k M f) f

/-- the fold's second count. -/
def nS (n' k M : Nat) (f : AF) : Nat := (DNfun2 (layT (gS n' k M f) []) (bS n' k M f) 1 (sS n' k M f)).2

/-- the modulus bound. -/
def Bsat (n' k M : Nat) (f : AF) : Nat := sqNat (M + 1) (depth2 (nS n' k M f))

/-- **Every nest modulus of the decider is at most Bsat.** -/
theorem sat_ms_le (n' k M : Nat) (f : AF) (hM : 2 ≤ M) :
    Found.Pnp2936.AllLe (Bsat n' k M f) (Found.Pnp2937.satMs n' k M (satB n' k M f) f) :=
  Found.Pnp2938.ms_le_all (M + 1) (gS n' k M f) (bS n' k M f) 1 (sS n' k M f) []
    (sat_consts n' k M f hM).1 (sat_consts n' k M f hM).2.1 (sat_consts n' k M f hM).2.2.1

theorem sat_s_pos (n' k M : Nat) (f : AF) (hM : 2 ≤ M) : 1 ≤ sS n' k M f := (sat_consts n' k M f hM).2.2.1

end Found.Pnp2944

#print axioms Found.Pnp2944.sat_ms_le
#print axioms Found.Pnp2944.sat_s_pos
