/-
  lib/acc/AccSatList.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, toward C2c): the satisfiability of
  sat_dec in the input form of the register-machine statement (5's answer of 2026-12-19 15:55): an assignment is a
  Bool list xs of length n read by asgL (the same clauses as found/Pnp191.asg).
    asg_ge, asg_row       asgL xs i = false for i ≥ |xs|;  asgL (rowFrom x 0 n) i = x i for i < n
    sat_list              (∃ xs, |xs| = n ∧ evA (asgL xs) f = true) ↔ (∃ x false from n, evA x f = true)
    sat_decL              (∃ xs, |xs| = k + n' ∧ evA (asgL xs) f = true) ↔ satDec n' k M f = true
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldSize

namespace LibAccSatList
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD LibAccFieldTable

/-- the assignment read from a list (as found/Pnp191.asg). -/
def asgL : List Bool → Nat → Bool
  | [], _ => false
  | b :: x, i => match i with
    | 0 => b
    | i + 1 => asgL x i

theorem asg_ge : ∀ (xs : List Bool) (i : Nat), xs.length ≤ i → asgL xs i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, i + 1, h => asg_ge xs i (Nat.le_of_succ_le_succ h)

theorem asg_row (x : Nat → Bool) : ∀ n s i, i < n → asgL (rowFrom x s n) i = x (s + i)
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, s, 0, _ => rfl
  | n + 1, s, i + 1, h => by
    show asgL (rowFrom x (s + 1) n) i = x (s + (i + 1))
    rw [asg_row x n (s + 1) i (Nat.lt_of_succ_lt_succ h)]
    exact congrArg x (by lib_nat)

/-- **Assignments as lists of length n.** -/
theorem sat_list (n : Nat) (f : AF) :
    (∃ xs : List Bool, xs.length = n ∧ evA (asgL xs) f = true) ↔
      (∃ x : Nat → Bool, (∀ i, n ≤ i → x i = false) ∧ evA x f = true) := by
  constructor
  · intro ⟨xs, hl, he⟩
    exact ⟨asgL xs, fun i hi => asg_ge xs i (by rw [hl]; exact hi), he⟩
  · intro ⟨x, hx, he⟩
    refine ⟨rowFrom x 0 n, len_rowFrom x 0 n, ?_⟩
    have hc : ∀ i, asgL (rowFrom x 0 n) i = x i := fun i =>
      match Nat.lt_or_ge i n with
      | Or.inl h => (asg_row x n 0 i h).trans (congrArg x (Nat.zero_add i))
      | Or.inr h => (asg_ge _ i (by rw [len_rowFrom]; exact h)).trans (hx i h).symm
    rw [LibAccRestrict.ev_congr _ _ hc f]; exact he

/-- **The decision in the list form.** -/
theorem sat_decL (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    (∃ xs : List Bool, xs.length = k + n' ∧ evA (asgL xs) f = true) ↔ satDec n' k M f = true :=
  (sat_list (k + n') f).trans (sat_dec n' k M d f hM hmod hd).2

end LibAccSatList

#print axioms LibAccSatList.asg_ge
#print axioms LibAccSatList.asg_row
#print axioms LibAccSatList.sat_list
#print axioms LibAccSatList.sat_decL
