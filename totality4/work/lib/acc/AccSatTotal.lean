/-
  lib/acc/AccSatTotal.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, C2b): the whole counted table phase
  of satDec as one value and one bound (the T n s piece 5 asked for, table part).
    tabRun n' F L           the counted pipeline insC → zetaC → anyC: (Bool, count)
    tab_val                 its Bool is anyF F (zeta (insL L n')), the satDec value
    tab_count               its count is 2^n' + |L|·(n'+1) + zc (insL L n') + 2^n'
    tab_le                  |L| ≤ 2^n' ⇒ count ≤ Ttab n' = (2n' + 3)·2^n';  Ttab_mono
    sat_run                 satDec n' k M f is the Bool of tabRun, and when A^Km ≤ n' (the sat_dec bound) its count is
                            ≤ Ttab n'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwBlow

namespace LibAccSatTotal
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccZetaTree LibAccSatTable LibAccTableCost LibAccSatD LibAccSatParam

theorem lenL_eq : ∀ L : List (List Nat), LibAccPolAnd.lenL L = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (lenL_eq L)

/-- the counted table phase. -/
def tabRun (n' : Nat) (F : Nat → Bool) (L : List (List Nat)) : Bool × Nat :=
  ((anyC F (zetaC (insC n' L).1).1).1,
   (insC n' L).2 + (zetaC (insC n' L).1).2 + (anyC F (zetaC (insC n' L).1).1).2)

theorem tab_spec (n' : Nat) (F : Nat → Bool) (L : List (List Nat)) :
    tabRun n' F L = (anyF F (zeta (insL L n')), 2 ^ n' + L.length * (n' + 1) + zc (insL L n') + nl (zeta (insL L n'))) := by
  unfold tabRun
  rw [ins_spec]
  show ((anyC F (zetaC (insL L n')).1).1, 2 ^ n' + L.length * (n' + 1) + (zetaC (insL L n')).2 + (anyC F (zetaC (insL L n')).1).2) = _
  rw [zeta_spec n' (insL L n') (full_insL n' L), any_spec]

theorem tab_val (n' : Nat) (F : Nat → Bool) (L : List (List Nat)) : (tabRun n' F L).1 = anyF F (zeta (insL L n')) := by
  rw [tab_spec]

theorem tab_count (n' : Nat) (F : Nat → Bool) (L : List (List Nat)) :
    (tabRun n' F L).2 = 2 ^ n' + L.length * (n' + 1) + zc (insL L n') + 2 ^ n' := by
  rw [tab_spec]
  show 2 ^ n' + L.length * (n' + 1) + zc (insL L n') + nl (zeta (insL L n')) = _
  rw [nl_full n' _ (full_zeta n' _ (full_insL n' L))]

/-- the table-phase bound. -/
def Ttab (n' : Nat) : Nat := (2 * n' + 3) * 2 ^ n'

theorem Ttab_mono {a b : Nat} (h : a ≤ b) : Ttab a ≤ Ttab b :=
  Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 3) (LibAccSatCost.pow2_mono h)

/-- **The count is at most Ttab n' when |L| ≤ 2^n'.** -/
theorem tab_le (n' : Nat) (F : Nat → Bool) (L : List (List Nat)) (hL : L.length ≤ 2 ^ n') : (tabRun n' F L).2 ≤ Ttab n' := by
  rw [tab_count]
  have hz : zc (insL L n') ≤ n' * 2 ^ n' := by
    have e := zc_full n' (insL L n') (full_insL n' L)
    rw [← e]
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ 1))
  have h1 : L.length * (n' + 1) ≤ 2 ^ n' * (n' + 1) := Nat.mul_le_mul_right _ hL
  have h2 : 2 ^ n' + L.length * (n' + 1) + zc (insL L n') + 2 ^ n' ≤
      2 ^ n' + 2 ^ n' * (n' + 1) + n' * 2 ^ n' + 2 ^ n' :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 _) hz) _
  refine Nat.le_trans h2 (Nat.le_of_eq ?_)
  show 2 ^ n' + 2 ^ n' * (n' + 1) + n' * 2 ^ n' + 2 ^ n' = (2 * n' + 3) * 2 ^ n'
  generalize 2 ^ n' = P
  lib_nat

/-- **satDec through the counted phase.** -/
theorem sat_run (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n') :
    satDec n' k M f = (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).1 ∧
    (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).2 ≤ Ttab n' := by
  refine ⟨(tab_val _ _ _).symm, tab_le _ _ _ ?_⟩
  rw [← lenL_eq]
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le (sat_dec n' k M d f hM hmod hd).1 (LibAccSatCost.pow2_mono hA))

end LibAccSatTotal

#print axioms LibAccSatTotal.lenL_eq
#print axioms LibAccSatTotal.tab_spec
#print axioms LibAccSatTotal.tab_val
#print axioms LibAccSatTotal.tab_count
#print axioms LibAccSatTotal.Ttab_mono
#print axioms LibAccSatTotal.tab_le
#print axioms LibAccSatTotal.sat_run
