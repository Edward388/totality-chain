/-
  lib/acc/AccSatCostC.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  per-call piece: one call of the SYM function satF in the counted model of AccTableCost/AccSatCostT (unit cost per
  arithmetic operation). After the build, satF c is xb (majZ S (nest ms (Int.ofNat c))) b for data S, ms, b fixed by
  the build; the call does |ms| balanced reductions bmod, one majority test and one flip.
    nestC, nest_spec      nest with its count: (nest ms y, |ms|)
    callC, call_spec      the counted call: value xb (majZ S (nest ms c)) b, count |ms| + 2
    len_msOf, len_glOf    |msOf Gl Bd D N| = |Gl|, |glOf S R ps kd n t L| = L
    ff_call               FF … c is a counted call with |ms| = Lm + 1 (the same S, ms, b for every c)
    sat_call              satF n' k M B f c is a counted call with count LmOf R (dpA g) + 3, g = wrapA (tr n' (orRest k f)),
                          R = |psUp facF M|; so cc ≤ (R + 1)·dpA g + 3 in sat_cost
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostT

namespace LibAccSatCostC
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccZetaTree LibAccSatTable LibAccTableCost LibAccSatD LibAccSatParam LibAccSatTotal LibAccSumFold

/-- nest with one count per balanced reduction. -/
def nestC : List Nat → Int → Int × Nat
  | [], y => (y, 0)
  | M :: Ms, y => (bmod M (nestC Ms y).1, (nestC Ms y).2 + 1)

theorem nest_spec : ∀ (ms : List Nat) (y : Int), nestC ms y = (nest ms y, ms.length)
  | [], _ => rfl
  | M :: Ms, y => by
    show (bmod M (nestC Ms y).1, (nestC Ms y).2 + 1) = (bmod M (nest Ms y), Ms.length + 1)
    rw [nest_spec Ms y]

/-- one counted call of the SYM function with build data S, ms, b. -/
def callC (S : Nat) (ms : List Nat) (b : Bool) (c : Nat) : Bool × Nat :=
  (xb (majZ S (nestC ms (Int.ofNat c)).1) b, (nestC ms (Int.ofNat c)).2 + 2)

theorem call_spec (S : Nat) (ms : List Nat) (b : Bool) (c : Nat) :
    callC S ms b c = (xb (majZ S (nest ms (Int.ofNat c))) b, ms.length + 2) := by
  unfold callC; rw [nest_spec]

theorem len_msOf : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat), (msOf Gl Bd D N).length = Gl.length
  | [], _, _, _ => rfl
  | (_, k, _, _) :: Gl, Bd, D, N => by
    show (msOf Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)).length + 1 = Gl.length + 1
    rw [len_msOf Gl]

theorem len_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) : ∀ L, (glOf S R ps kd n t L).length = L
  | 0 => rfl
  | L + 1 => congrArg (· + 1) (len_glOf S R ps kd n t L)

/-- **FF is a counted call** with |ms| = Lm + 1. -/
theorem ff_call (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) :
    ∃ (S : Nat) (ms : List Nat) (b : Bool), (∀ c, FF n R ps fac f kd B Lm Fs c = (callC S ms b c).1) ∧ ms.length = Lm + 1 := by
  refine ⟨lenS (PF n R ps fac f kd B Lm Fs),
    msOf (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))
      (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
      (lenS (PF n R ps fac f kd B Lm Fs)),
    (compF R ps fac f n).2.2, fun c => ?_, ?_⟩
  · rw [call_spec]; rfl
  · rw [len_msOf, len_glOf]

/-- **One call of satF**: a counted call with count LmOf R (dpA g) + 3. -/
theorem sat_call (n' k M B : Nat) (f : AF) :
    ∃ (S : Nat) (ms : List Nat) (b : Bool), (∀ c, satF n' k M B f c = (callC S ms b c).1) ∧
      ∀ c, (callC S ms b c).2 = LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 3 :=
  match ff_call (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 B
      (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))
      (LibAccSeedD.seedD (eOf B) B (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))
        (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) with
  | ⟨S, ms, b, h1, h2⟩ => ⟨S, ms, b, h1, fun c => by rw [call_spec, h2]⟩

theorem lm_le (R d : Nat) : LmOf R d + 3 ≤ (R + 1) * d + 3 :=
  Nat.add_le_add_right (Nat.sub_le _ 1) 3

end LibAccSatCostC

#print axioms LibAccSatCostC.nest_spec
#print axioms LibAccSatCostC.call_spec
#print axioms LibAccSatCostC.len_msOf
#print axioms LibAccSatCostC.len_glOf
#print axioms LibAccSatCostC.ff_call
#print axioms LibAccSatCostC.sat_call
#print axioms LibAccSatCostC.lm_le
