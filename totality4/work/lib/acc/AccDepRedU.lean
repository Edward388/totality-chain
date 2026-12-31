/-
  lib/acc/AccDepRedU.lean — T46 shared library, P vs NP cell 5' (round 1559, Q2d step 7: need_of_symand). The
  target NeedW5 (equivalent to PowLB, LibAccW5Need) now follows from one lower bound on SYM of ANDs.
  SymLB n s: no SYM of ANDs with AND fan-in at most s and fewer than 2^s ANDs computes the reachability bit
  rch x n 0 0 of W5-STCONN on n layers (on all inputs that are false beyond the 25 n edge bits).
  sB M n D W is the fan-in bound that sym_of_compW gives for a circuit of depth D with W wires.
  need_of_symand: if for all K, C, d0 some t, m (m at least 1) give SymLB at n = m^(t+1), D = (t+1) d0,
  W = 2^t (t+1) C m^(K+t), then NeedW5 M. So the whole of PowLB is reduced to SymLB (with sB polylogarithmic
  in n for fixed d0, polynomial W).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRedT
import lib.acc.AccW5Need
namespace LibAccDepRedU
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

/-- the AND fan-in bound of sym_of_compW. -/
def sB (M n D W : Nat) : Nat :=
  (cC M M ((M * M + 1) * (3 * D + 1 + 1)) * depth (LibAccDepRedT.bW M n W D)) ^ kKm ((M * M + 1) * (3 * D + 1 + 1))

/-- **SymLB n s**: no SYM of fewer than 2^s ANDs of fan-in at most s computes the bit rch x n 0 0 (on all inputs
  that are false beyond the 25 n edge bits). -/
def SymLB (n s : Nat) : Prop :=
  ∀ (A : List (List Nat)) (F : Nat → Bool), FanL s A → lenL A < 2 ^ s →
    ¬ ∀ x : Nat → Bool, (∀ i, 25 * n ≤ i → x i = false) → LibAccW5Reach.rch x n 0 0 = F (cntA x A)

/-- **comp_symlb**: SymLB at the bound of sym_of_compW rules out the circuit. -/
theorem comp_symlb (M : Nat) (hM : 2 ≤ M) (n D W : Nat) (hS : SymLB n (sB M n D W)) :
    ¬ LibAccW5SplitG.CompG (LibAccW5SplitG.AccG M) n D W := fun hC =>
  match LibAccDepRedT.sym_of_compW M hM n D W hC with
  | ⟨_, h⟩ =>
    match h 0 0 (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 4) with
    | ⟨hev, hfan, hlen⟩ =>
      hS _ _ hfan hlen hev

/-- **need_of_symand**: SymLB along the PowLB parameters gives NeedW5 M (hence PowLB). -/
theorem need_of_symand (M : Nat) (hM : 2 ≤ M)
    (h : ∀ K C d0 : Nat, ∃ t m : Nat, 1 ≤ m ∧
      SymLB (m ^ (t + 1)) (sB M (m ^ (t + 1)) ((t + 1) * d0) (2 ^ t * (t + 1) * (C * m ^ (K + t))))) :
    LibAccW5Need.NeedW5 M := fun K C d0 =>
  match h K C d0 with
  | ⟨t, m, hm, hS⟩ => ⟨t, m, hm, comp_symlb M hM _ _ _ hS⟩

end LibAccDepRedU

#print axioms LibAccDepRedU.comp_symlb
#print axioms LibAccDepRedU.need_of_symand
