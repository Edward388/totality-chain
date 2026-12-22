/-
  lib/acc/AccFieldCost28.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F28: the size of the
  formula gOf of the table (AccFieldCost26) in terms of f. A restriction rs k a never adds variable leaves (lvr_rs),
  so the OR of the 2^k restrictions has at most 2^k·lvA f leaves (lv_orRest); with orRest_shape this bounds the
  translation count of AccFieldCost27:
      (trC n' (orRest k f)).2 ≤ 2^k·(szA f + lvA f) + 1 + 2^k·lvA f                            (tr_orRest_le)
    lvr_rs, lvrL_rs, lv_toAFL, lv_orRest, lvEqA, lvEqL, tr_orRest_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost27

namespace LibAccFieldCost28
open Found.Pnp815 LibAccCompose LibAccRestrict LibAccFieldCost27 LibAccModelTr LibAccLayerC

mutual
theorem lvr_rs (k : Nat) (a : List Bool) : ∀ f : AF, LibAccCompose.lvA (rs k a f) ≤ LibAccCompose.lvA f
  | .var i => by
    show LibAccCompose.lvA (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k)) ≤ 1
    cases Nat.blt i k with
    | true => cases nthB a i <;> exact Nat.zero_le _
    | false => exact Nat.le_refl _
  | .neg f => lvr_rs k a f
  | .andG l => lvrL_rs k a l
  | .orG l => lvrL_rs k a l
  | .modG _ l => lvrL_rs k a l
theorem lvrL_rs (k : Nat) (a : List Bool) : ∀ l : AFL, LibAccCompose.lvL (rsL k a l) ≤ LibAccCompose.lvL l
  | .nil => Nat.zero_le _
  | .cons f l => Nat.add_le_add (lvr_rs k a f) (lvrL_rs k a l)
end

theorem lv_toAFL (k : Nat) (f : AF) : ∀ as : List (List Bool),
    LibAccCompose.lvL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) as)) ≤ as.length * LibAccCompose.lvA f
  | [] => Nat.zero_le _
  | a :: as => by
    show LibAccCompose.lvA (rs k a f) + LibAccCompose.lvL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) as)) ≤
      (as.length + 1) * LibAccCompose.lvA f
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (lvr_rs k a f) (lv_toAFL k f as)) (Nat.le_of_eq (Nat.add_comm _ _))

/-- **The leaves of the OR of the restrictions.** -/
theorem lv_orRest (k : Nat) (f : AF) : LibAccCompose.lvA (orRest k f) ≤ 2 ^ k * LibAccCompose.lvA f := by
  show LibAccCompose.lvL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) (allBits k))) ≤ _
  have h := lv_toAFL k f (allBits k)
  rw [len_allBits] at h
  exact h

mutual
theorem lvEqA : ∀ f : AF, LibAccRestrict.lvA f = LibAccCompose.lvA f
  | .var _ => rfl
  | .neg f => lvEqA f
  | .andG l => lvEqL l
  | .orG l => lvEqL l
  | .modG _ l => lvEqL l
theorem lvEqL : ∀ l : AFL, LibAccRestrict.lvL l = LibAccCompose.lvL l
  | .nil => rfl
  | .cons f l => by
    show LibAccRestrict.lvA f + LibAccRestrict.lvL l = LibAccCompose.lvA f + LibAccCompose.lvL l
    rw [lvEqA f, lvEqL l]
end

/-- **The translation count of the table formula.** -/
theorem tr_orRest_le (n' k M : Nat) (f : AF) (hM : ModLe M f) :
    (trC n' (orRest k f)).2 ≤ 2 ^ k * (szA f + LibAccCompose.lvA f) + 1 + 2 ^ k * LibAccCompose.lvA f := by
  rw [trC_cnt]
  have h1 := (orRest_shape k f M hM).2.1
  rw [lvEqA f] at h1
  exact Nat.add_le_add h1 (lv_orRest k f)

end LibAccFieldCost28

#print axioms LibAccFieldCost28.lvr_rs
#print axioms LibAccFieldCost28.lvrL_rs
#print axioms LibAccFieldCost28.lv_toAFL
#print axioms LibAccFieldCost28.lv_orRest
#print axioms LibAccFieldCost28.lvEqA
#print axioms LibAccFieldCost28.lvEqL
#print axioms LibAccFieldCost28.tr_orRest_le
