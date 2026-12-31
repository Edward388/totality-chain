/-
  T330 piece 3292. found/Pnp3292 -- chain 3, step C3-7 s4 (18t-10a): the AND list and SYM function with the computed
  seed table. LDQ and FDQ are window 4's LD and FD (AccSymClosedMD) with the seed table FsQ of Pnp3286 (computed by
  the front program) in place of seedD. Since acc_sym_closed_mF takes any seed table meeting SeedOK on the prime list
  (hFs_Q), the formula is the SYM gate FDQ over the AND list LDQ with the same fan-in and length bounds
  (acc_sym_closed_mQ).
    * LDQ, FDQ, acc_sym_closed_mQ.
  CIC dependence: none.
-/
import found.Pnp3286
import lib.acc.AccSymClosedMD
namespace Found.Pnp3292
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD
open LibAccSymClosedMD

/-- the AND list with the computed seed table. -/
def LDQ (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B : Nat) : List (List Nat) :=
  LF n R ps fac f kd B (LmOf R (dpA f)) (Found.Pnp3286.FsQ (eOf B) B (tF n R ps fac f (LmOf R (dpA f))))

/-- the SYM function with the computed seed table. -/
def FDQ (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B : Nat) : Nat → Bool :=
  FF n R ps fac f kd B (LmOf R (dpA f)) (Found.Pnp3286.FsQ (eOf B) B (tF n R ps fac f (LmOf R (dpA f))))

/-- **an ACC0[m] formula as one SYM gate over AND gates, with the computed seed table.** -/
theorem acc_sym_closed_mQ (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B d E : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : (R + 1) * szA f ≤ 2 * B)
    (hd1 : 1 ≤ dpA f) (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) :
    (∀ x, evA x f = FDQ n R ps fac f kd B (cntA (nthB (varL n x)) (LDQ n R ps fac f kd B))) ∧
      FanL ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) (LDQ n R ps fac f kd B) ∧
      lenL (LDQ n R ps fac f kd B) < 2 ^ ((cC K E ((R + 1) * d) * depth B) ^ kKm ((R + 1) * d)) := by
  have hf0 : 1 ≤ depth (4 * B) := depth_pos (Nat.le_trans hB1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
    (Nat.mul_le_mul_right B (Nat.succ_le_succ (Nat.zero_le 3)))))
  have hL : (R + 1) * dpA f = LmOf R (dpA f) + 1 :=
    (pred_add _ (Nat.le_trans hd1 (le_mul_l (dpA f) (R + 1) (Nat.le_add_left 1 R)))).symm
  have he : eOf B + 1 = depth (4 * B) := pred_add _ hf0
  have hP : ∀ q, LibAccMixedSeeds.MemN q (kd :: LibAccMixedSeeds.qsUp ps R) → 1 ≤ q ∧ Prime1 q :=
    fun q hq => LibAccMixedSem.allPr_mem _ q (show LibAccMixedSeeds.AllPr (kd :: LibAccMixedSeeds.qsUp ps R) from
      ⟨hkd, LibAccMixedSem.allPr_qsUp ps R hps R (Nat.le_refl R)⟩) hq
  exact acc_sym_closed_mF n R ps fac f kd K B d E hR hv hcf hkd hps hKd hKp hB hRB hB1 hn hsz hd hE
    (LmOf R (dpA f)) (eOf B) hL he _ (Found.Pnp3286.hFs_Q _ hP (eOf B) B _)

end Found.Pnp3292

#print axioms Found.Pnp3292.acc_sym_closed_mQ
